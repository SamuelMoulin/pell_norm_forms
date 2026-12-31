# Audit [M] du lemme de disjonction l >= 7 (TN02 v5.0, Lemma "l-adic disjointness"; Corollary "Euler factorization").
# Usage : python3 -I check_disjointness_odd_ell.py X ell   (ex. 200000000 7). Pur Python.
# Controle : frequences locales d'echec et independance
# vis-a-vis des classes 2-, 3-, 5-adiques et du symbole (3/p) dans E, (5/p) dans O (etiquettes tau3, tau5).
# Comptages et tests d'appartenance en arithmetique entiere ; flottants uniquement pour les taux theoriques lambda, nu et les statistiques finales (SE, chi2).
import sys, math
from collections import defaultdict
X=int(sys.argv[1]); L=int(sys.argv[2]) if len(sys.argv)>2 else 7
s=bytearray([1])*(X+1); s[0]=s[1]=0
for i in range(2,math.isqrt(X)+1):
    if s[i]: s[i*i::i]=bytearray(len(range(i*i,X+1,i)))
def sqrtmod(a,p):
    a%=p
    if p%4==3: return pow(a,(p+1)//4,p)
    q,ss=p-1,0
    while q%2==0: q//=2; ss+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    m,c,t,r=ss,pow(z,q,p),pow(a,q,p),pow(a,(q+1)//2,p)
    while t!=1:
        i,t2=0,t
        while t2!=1: t2=t2*t2%p; i+=1
        b=pow(c,1<<(m-i-1),p); m,c,t,r=i,b*b%p,t*b*b%p,r*b%p
    return r
def v(n,l):
    k=0
    while n%l==0: n//=l; k+=1
    return k
def vord(x,p,l,s):  # l-adic valuation of ord_p(x), s=v_l(p-1)
    y=pow(x,(p-1)//l**s,p); j=0
    while y!=1: y=pow(y,l,p); j+=1
    return j
lam=1-L/(L**3-1); nu=(L**5-2*L**2-L-1)/((L**3-1)*(L**2+1))
stats={'E':defaultdict(lambda:[0,0]),'O':defaultdict(lambda:[0,0]),'J':defaultdict(lambda:[0,0])}
tot={'E':[0,0],'O':[0,0],'J':[0,0]}
for p in range(7,X+1):
    if not s[p] or p==L: continue
    c2=pow(2,(p-1)//2,p)==1
    if not c2: continue
    c3=pow(3,(p-1)//2,p)==1; c5=pow(5,(p-1)//2,p)==1
    chans=[]
    if c5: chans.append('E')
    if c3: chans.append('O')
    if c3 and c5: chans.append('J')
    if not chans: continue
    sl=v(p-1,L)
    for ch in chans: tot[ch][0]+=1
    if sl==0: continue
    r2=sqrtmod(2,p); eps=(1+r2)%p
    ve=vord(eps,p,L,sl)
    out={}
    if c5:
        phi=(1+sqrtmod(5,p))*pow(2,p-2,p)%p; vp=vord(phi,p,L,sl); okE=vp<=ve; out['E']=okE
    if c3:
        e3=(2+sqrtmod(3,p))%p; v3=vord(e3,p,L,sl); okO=v3<=ve; out['O']=okO
    if c3 and c5: out['J']=okE and okO
    # classes
    s2=v(p-1,2); s3=v(p-1,3); s5=v(p-1,5)
    k2=(min(s2,5), min(vord(eps,p,2,s2),5))
    k3=(min(s3,3), min(vord(eps,p,3,s3),3) if s3 else 0)
    k5=(min(s5,2), min(vord(eps,p,5,s5),2) if s5 else 0)
    for ch,ok in out.items():
        tot[ch][1]+= (not ok)
        for name,key in (('2adic',k2),('3adic',k3),('5adic',k5),('tau3' if ch=='E' else 'tau5' if ch=='O' else 'none',(c3 if ch=='E' else c5 if ch=='O' else 0))):
            st=stats[ch][(name,key)]; st[0]+=1; st[1]+= (not ok)
def _unused(): pass
def chi2_sf(x,k):  # Wilson-Hilferty
    if k<=0: return float('nan')
    z=((x/k)**(1/3)-(1-2/(9*k)))/math.sqrt(2/(9*k))
    return 0.5*math.erfc(z/math.sqrt(2))
print(f"X={X}, ell={L}: lambda={lam:.6f}, nu={nu:.6f}")
for ch,th in (('E',lam),('O',lam),('J',nu)):
    n,f=tot[ch]; q=1-th; se=math.sqrt(q*(1-q)/n)
    print(f" canal {ch}: n={n}, echecs={f}, freq echec={f/n:.6f}, theorie={q:.6f}, ecart={(f/n-q)/se:+.2f} SE")
    # homogeneity within p=1 mod ell: compare each class rate to pooled rate
    for name in ('2adic','3adic','5adic','tau3','tau5'):
        cells=[(k,vv) for (nm,k),vv in stats[ch].items() if nm==name and vv[0]>=50]
        if not cells: continue
        N=sum(c[1][0] for c in cells); F=sum(c[1][1] for c in cells); r=F/N
        chi=sum((c[1][1]-c[1][0]*r)**2/(c[1][0]*r*(1-r)) for c in cells)
        print(f"   homogeneite vs classe {name}: {len(cells)} classes, chi2={chi:.1f}, ddl={len(cells)-1}, p~{chi2_sf(chi,len(cells)-1):.2f}")
for ch in 'EO':
    nm='tau3' if ch=='E' else 'tau5'
    for (n_,k),vv in sorted(stats[ch].items(),key=str):
        if n_==nm: print(f"   {ch} {nm}={k}: n(p=1 mod ell)={vv[0]}, echecs={vv[1]}, taux={vv[1]/vv[0]:.5f}")
