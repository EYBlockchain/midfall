import re,sys,os
P='/Users/juliencoolen/midfall/.claude/worktrees/solidity-verifier-lean4-review-f84076/formal/.lake/packages/'
W='/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011/formal/'
R=re.compile(r'^\s*(@\[[^\]]*\]\s*)?(open .* in\s*)?((public|private|protected|noncomputable|nonrec|local)\s+)*(theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque|axiom)\s+(\S+)')
def ends(l,i):
    d=0
def stmt(lines,i,full=False):
    kind=R.match(lines[i]).group(5)
    if kind in('structure','class','inductive'):
        full=True
    out=[];d=0
    for j in range(i,min(i+60,len(lines))):
        l=lines[j]
        if full:
            if j>i and l.strip()=='' : break
            out.append(l);continue
        k=0;stop=None
        while k<len(l):
            c=l[k]
            if c in '([{⟨': d+=1
            elif c in ')]}⟩': d-=1
            elif d==0 and l.startswith(':=',k): stop=k;break
            elif d==0 and re.match(r'where\s*$',l[k:]) : stop=k;break
            k+=1
        if d==0 and stop is None and j>i and re.match(r'\s*\|',l): break
        if stop is not None:
            if kind in('def','abbrev','instance'):
                # include short body
                rest=[l]
                for m in range(j+1,min(j+14,len(lines))):
                    if lines[m].strip()=='' : break
                    rest.append(lines[m])
                return out+rest
            s=l[:stop].rstrip()
            if s.strip(): out.append(s)
            return out
        out.append(l)
    return out
def show(root,f,names,full=False):
    lines=open(root+f).read().split('\n'); r=[]
    idx={}
    for i,l in enumerate(lines):
        m=R.match(l)
        if m: idx.setdefault(m.group(6).split('.{')[0].rstrip(':'),[]).append(i)
    for n in names:
        if n not in idx: r.append(f'!!MISSING {n} in {f}'); continue
        for i in idx[n]:
            r.append(f'-- {f}:{i+1}'); r+=stmt(lines,i,full)
    return '\n'.join(r)
def names(root,f):
    return [m.group(6) for m in map(R.match,open(root+f).read().split('\n')) if m]
if __name__=='__main__':
    root={'P':P,'W':W}[sys.argv[1]]
    for f in sys.argv[2:]: print(show(root,f,list(dict.fromkeys(names(root,f))))); print()
