"""Second, separately written check of the formulas: matrix elements, the bounds for four edges, class 5.2, the cubic vertex, the Pell families,
class 6.26 and the spins printed in Table 1, all against the operator built from the spin matrices.  Double precision."""
import random,re
from second_operator import *
random.seed(2212); c5,c6,c7=load(); tr={(0,1,2):1}
d=max(np.abs(absspec(inv_op(tw,tq))-kron_spec(tw,tq)).max() for tw,tq in (((1,1,1,1),tr),((2,1,2,3),tr),((2,2,2,2),tr),((1,1,2,1,1),{(0,1,2):1,(0,2,4):-2,(1,2,3):3,(1,3,4):1}))); print("operator on the weight-0 space against full Kronecker products: %.0e"%d); assert d<1e-12
worst=0; ntest=0; ratio=9; arg=None
for _ in range(60):
    tw=[random.randint(1,7) for _ in range(4)]
    if sum(tw)%2: continue
    p,q,u,r=[t/2 for t in tw]; l0=max(abs(p-q),abs(u-r)); L=min(p+q,u+r)+1; Tn=round(L-l0)
    if Tn<1: continue
    A=inv_op(tw,tr); assert len(A)==Tn,(tw,len(A),Tn); b=[me(l0+k,p,q,u,r) for k in range(1,Tn)]
    w=absspec(A); w2=np.sort(np.abs(np.linalg.eigvalsh(np.diag(b,1)+np.diag(b,-1)))) if Tn>1 else np.zeros(1)
    worst=max(worst,np.abs(w-w2).max()); ntest+=1
print("matrix elements: four-valent spectra, cases",ntest,"max difference %.1e"%worst); assert worst<1e-10
def low(tw):
    a,b,c,d=[t/2 for t in tw]; l0=max(abs(a-b),abs(c-d)); L=min(a+b,c+d)+1; Tn=round(L-l0)
    if Tn<2: return None
    o=[me(l0+k,a,b,c,d) for k in range(1,Tn)]; 
    s=np.sort(np.abs(np.linalg.eigvalsh(np.diag(o,1)+np.diag(o,-1))))[Tn%2]; H=sum(1/k for k in range(1,Tn)); return s,s/(L*Tn/(32*2**.5*H)),L,Tn
best=(9,);mins=(9,)
for tw in [[random.choice((random.randint(1,8),random.randint(1,250))) for _ in range(4)] for _ in range(1500)]+[[a,a,b,b] for a in range(1,40,3) for b in range(1,260,37)]+[[a,1,a,1] for a in range(1,400,13)]+[[n,n,n,n] for n in (1,2,3,10,50,150,300)]+[[a,b,a+b-2,2] for a in (3,50,200) for b in (3,50,200)]:
    if sum(tw)%2: continue
    r=low(tw)
    if r: best=min(best,(r[1],tw)); mins=min(mins,(r[0],tw))
print("four edges, spins up to 130: smallest value/bound %.3f at"%best[0],best[1]); assert best[0]>1
bad=0
for t in itertools.combinations_with_replacement(range(1,15),4):
    if sum(t)%2 or t[3]>=sum(t[:3]): continue
    a,b,c,d=[y/2 for y in t]; bad+=min(a+d,b+c)+1<2*d/3+1-1e-9; w=[low(p) for p in ((t[0],t[3],t[1],t[2]),(t[0],t[1],t[2],t[3]),(t[0],t[2],t[1],t[3]))]
    if w[0]: assert max(abs(w[0][0]-x[0]) for x in w)<1e-9*(1+w[0][0]) and w[0][0]>(t[3]+3)/(48*2**.5)
print("four edges: the three pairings give one value, second bound holds, pairs with L < 2 jmax/3 + 1:",bad); assert bad==0
cub=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
q_=lambda l,n1,n2:l*math.sqrt((n1*n1-l*l)*(n2*n2-l*l)/(4*l*l-1))
for a,b in ((1,1),(1,2),(2,2),(2,3),(3,3)):
    w=absspec(inv_op((a,a,b,b,1,1),eps_of(cub))); n1,n2=a+1,b+1; n=min(n1,n2); pr=[]
    for s in (0,1):
        o=[];l=s
        while l+1<n:
            k=l-s; o.append(math.sqrt((l+2)/(l+1))*q_(l+1,n1,n2) if k%2==0 else math.sqrt(l/(l+1))*q_(l+1,n1,n2)); l+=1
        pr+=list(np.abs(np.linalg.eigvalsh(np.diag(o,1)+np.diag(o,-1)))) if o else [0]
    A=np.sort([x for x in pr if x>1e-9]); B=w[w>1e-9]; print("cubic vertex, 2j, 2j' =",(a,b),"paths against the operator %.0e, smallest %.4f, bound %.4f"%(np.abs(A-B).max(),B[0],math.sqrt(3*n/2/math.pi**2))); assert len(A)==len(B) and np.abs(A-B).max()<1e-10 and B[0]>math.sqrt(3*n/2/math.pi**2)
area=lambda a,b,c:math.sqrt(max(0,((b+c)**2-a*a)*(a*a-(b-c)**2)))/4
def tri(j,k,K): return area(j+.5,k+.5,K+.5)
e=eps_of(c6[4]['v']); err=0
for tw in ((1,2,1,2,2,1),(1,3,1,2,3,3),(1,2,1,3,3,1),(1,4,1,3,2,3)):   # edges 1,3 spin 1/2; triples (1,2,4),(3,5,6)
    if sum(tw)%2: continue
    w=absspec(inv_op(tw,e)); pr=[]; K=.5 if (tw[0]+tw[1]+tw[3])%2 else 0
    while K<=min(tw[0]+tw[1]+tw[3],tw[2]+tw[4]+tw[5])/2:
        def ev(j,k):
            ls=[l for l in (j-.5,j+.5) if l>=0 and abs(l-k)<=K<=l+k]; 
            return [tri(j,k,K),-tri(j,k,K)] if len(ls)==2 else [0.]*len(ls)
        for a in ev(tw[1]/2,tw[3]/2):
            for b in ev(tw[4]/2,tw[5]/2): pr.append(abs(2*(a+b)))
        K+=1
    assert len(pr)==len(w),(len(pr),len(w),tw); err=max(err,np.abs(np.sort(pr)-w).max())
print("6.4 = 2(+-A+-B): max difference %.1e"%err)
assert err<1e-10
w=absspec(inv_op((1,4,1,2,1,4,3),eps_of(c7[38]['v']))); x=(math.sqrt(24)-math.sqrt(23))/2; print("7.38 y=5: predicted %.8f nearest %.8f"%(x,w[np.argmin(abs(w-x))]),"dim",len(w)); assert abs(w-x).min()<1e-10
e=eps_of(c7[4]['v']); err=0
for tw in ((1,1,2,1,2,1,2),(1,1,2,2,1,2,3),(1,1,3,2,2,3,2)):   # triples (0,2,4),(1,3,6), edge 5 joins K1,K2
    if sum(tw)%2: continue
    def lev(j,k):
        o=[]; K=.5 if (1+round(2*j)+round(2*k))%2 else 0
        while K<=.5+j+k:
            ls=[l for l in (j-.5,j+.5) if l>=0 and abs(l-k)<=K<=l+k]
            o+= [(K,tri(j,k,K)),(K,-tri(j,k,K))] if len(ls)==2 else [(K,0.)]*len(ls)
            K+=1
        return o
    w=absspec(inv_op(tw,e)); pr=[abs(2*(a+b)) for K1,a in lev(tw[2]/2,tw[4]/2) for K2,b in lev(tw[3]/2,tw[6]/2) if abs(K1-K2)<=tw[5]/2<=K1+K2 and (round(2*(K1+K2))+tw[5])%2==0]
    assert len(pr)==len(w),(len(pr),len(w)); err=max(err,np.abs(np.sort(pr)-w).max())
print("7.4 = 2(+-A+-B) with edge 5 joining K1,K2: max difference %.1e"%err)
assert err<1e-10
for n in (4,5):
    w=absspec(inv_op((1,n-2,2,n-1,n,n),eps_of(c6[26]['v']))); b=2.**(2-n)*(n-2)*(2*n-1)*n**.5; print("6.26, n =",n,"dimension",len(w),"smallest %.5f bound %.4f"%(w[0],b)); assert len(w)==6*n-8 and 1e-9<w[0]<b
rows=[r for r in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","paper","table6.tex")).read().split("\\\\") if r.strip()]; cnt=0
for r in rows:
    f=[x.strip() for x in r.split("&")]; v=[tuple(int(y) for y in m) for m in re.findall(r"\((-?\d+),(-?\d+),(-?\d+)\)",f[4])]; m=re.search(r"no gap: \$\((.*)\)\$",f[5])
    if not m or "3x" in m.group(1): continue
    toks=re.sub(r"\\frac\{?1\}?\{?2\}?","0.5",m.group(1)).split(","); w=[nz(absspec(inv_op([round(2*eval(y,{"x":x})) for y in toks],eps_of(v)))) for x in (3,4,6)]; assert w[0]>w[1]>w[2]; cnt+=1
print("Table 1: rows with spins x whose smallest eigenvalue falls at x = 3, 4, 6:",cnt); assert cnt==22
print("ALL CHECKS PASSED")
