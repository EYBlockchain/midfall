import sys, os
sys.path.insert(0, os.path.dirname(__file__))
import closure as c
def built36(pk, m):
    t=os.path.join(pk,'.lake/build/lib/lean',m.replace('.','/')+'.trace')
    try: return 'Lean 4.36.0' in open(t).read()
    except Exception: return False
c.built=built36
for m in sys.argv[1:]:
    cl=c.closure([m]); nb=[x for x,b in cl.items() if not b]
    print(m, 'closure', len(cl), 'not built at 4.36:', len(nb))
