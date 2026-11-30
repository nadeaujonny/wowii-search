import sys,re,collections
from fractions import Fraction
best={}
def upd(key,val,g):
    if key not in best or val<best[key][0]: best[key]=(val,1,g)
    elif val==best[key][0]: best[key]=(val,best[key][1]+1,best[key][2])
for line in sys.stdin:
    g,inv=line.split('|'); f,b,p,tree,path,rad,kappa,maxl,suml,sumecc,maxde,sigma,delta,ham,c4=map(int,inv.split())
    n=int(re.search(r'n=(\d+)',g).group(1))
    upd((n,'72: tree-(avgecc+maxl/3)'),Fraction(3*n*tree-3*sumecc-n*maxl,3*n),g)
    if not ham:
        upd((n,'199 nontraceable: tree-2-kappa'),max(tree-2,0)-kappa,g)
        upd((n,'189 nontraceable: maxde-1-sigma'),maxde-1-sigma,g)
    if delta==1: upd((n,'84 pendant: tree-2rad'),tree-2*rad,g)
for k in sorted(best,key=lambda k:(k[1],k[0])):
    v,c,g=best[k]; print(k[1],'n=%d'%k[0],'min=%s'%(float(v) if isinstance(v,Fraction) else v),'count=%d'%c,'|',g.strip()[:110])
