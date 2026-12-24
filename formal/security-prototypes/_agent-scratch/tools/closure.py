import re, os, sys
L='/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011/formal/.lake/packages'
roots={'ArkLib':L+'/ArkLib','VCVio':L+'/VCVio','ToMathlib':L+'/VCVio','CompPoly':L+'/CompPoly','PolyFun':L+'/PolyFun','QuantumFoundations':L+'/QuantumFoundations','Cslib':L+'/cslib', 'CompPolyToMathlib': L+'/CompPoly'}
def src(m):
    top=m.split('.')[0]
    for pk in [roots.get(top)] if top in roots else []:
        p=os.path.join(pk, m.replace('.','/')+'.lean')
        if os.path.exists(p): return pk,p
    # search all
    for pk in set(roots.values()):
        p=os.path.join(pk, m.replace('.','/')+'.lean')
        if os.path.exists(p): return pk,p
    return None,None
def built(pk,m):
    return os.path.exists(os.path.join(pk,'.lake/build/lib/lean',m.replace('.','/')+'.olean'))
cache={}
def imports(m):
    if m in cache: return cache[m]
    pk,p=src(m)
    if p is None: cache[m]=None; return None
    txt=open(p).read()
    # strip block comments roughly: only take header region
    ims=re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)', txt, re.M)
    cache[m]=ims; return ims
def closure(ms):
    seen={}; st=list(ms)
    while st:
        m=st.pop()
        if m in seen: continue
        ims=imports(m)
        if ims is None: continue  # mathlib/std/etc
        pk,p=src(m)
        seen[m]=built(pk,m)
        st.extend(ims)
    return seen
if __name__=='__main__':
    tot={}
    for m in sys.argv[1:]:
        c=closure([m]); nb=[x for x,b in c.items() if not b]
        tot.update(c)
        import collections
        byp=collections.Counter(x.split('.')[0] for x in nb)
        print(f'{m}: closure {len(c)} (non-mathlib), not built {len(nb)} {dict(byp)}')
    nb=[x for x,b in tot.items() if not b]
    print('UNION not built:', len(nb), 'of', len(tot))
    if os.environ.get('LIST'):
        for x in sorted(nb): print('  ',x)
