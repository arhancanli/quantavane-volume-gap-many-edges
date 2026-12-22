"""Second, separately written check of all certificates: own reduction to the weight space (integer matrices), own test of the degrees by
finite differences, and eight random classes against the operator built from the spin matrices. python-flint."""
import sys,time,random
from flint import fmpz_mat
from second_operator import *
t0=time.time(); c5,c6,c7=load()
def cert(mat,n,bound):
    vals=[]; 
    for s in range(bound+1): M=mat(s); assert len(M)==n; vals.append([int(z) for z in fmpz_mat(n,n,[y for r in M for y in r]).charpoly().coeffs()])
    k0=min(k for k in range(n+1) if any(v[k] for v in vals)); a=degs([v[k0] for v in vals]); b=degs([v[k0+2] for v in vals]); return k0,a,b
def two(c,N):
    h=c['family']; tw,dd,P,L=list(h['small']),h['d2'],h['P'],h['L']; small=[i for i in range(N) if i not in (P,L)]; t=tau_of(eps_of(c['v']),N); A,B=reduced(t,tw,small,P,L,dd); n=len(A)
    mat=lambda X:[[X*A[i][j]+B[i][j] for j in range(n)] for i in range(n)]; return mat,n
for N,cl in ((6,c6),(7,c7)):
    good=0
    for c in cl:
        h=c.get('family')
        if not h: continue
        if h['kind']=='two large spins':
            mat,n=two(c,N); k0,a,b=cert(mat,n,n)
        else:
            Z,P,L=h['Z'],h['P'],h['L']; small=[i for i in range(N) if i not in (P,L)]; big=small.index(Z); t=tau_of(eps_of(c['v']),N)
            def mat(s):
                z=6+s; tw=list(h['small']); tw.insert(big,2*z); A,B=reduced(t,tw,small,P,L,h['d2']); n=len(A); return [[6*z*A[i][j]+B[i][j] for j in range(n)] for i in range(n)]
            n=len(mat(0)); k0,a,b=cert(mat,n,3*n); print(c['name'],"three large spins: size",n,"kernel",k0,"degrees",a[0],"<",b[0])
        assert a[0]<b[0]; good+=1
    print(N,"edges: certificates confirmed",good,"%.0f s"%(time.time()-t0),flush=True); assert good=={6:23,7:351}[N]
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 31415); pool=lambda cl:[c for c in cl if c.get('family',{}).get('kind')=='two large spins']
for N,c in [(6,c) for c in random.sample(pool(c6),4)]+[(7,c) for c in random.sample(pool(c7),4)]:
    h=c['family']; tw,dd,P,L=list(h['small']),h['d2'],h['P'],h['L']; mat,n=two(c,N); row=[]; err=0; s=sum(tw)
    for X in ((s,s+4,s+8) if N==6 else (s,s+3)):
        full=list(tw)
        for p,v in sorted(((P,X),(L,X+dd))): full.insert(p,v)
        w=absspec(inv_op(full,eps_of(c['v']))); u=np.sort(np.abs(np.linalg.eigvals(np.array(mat(X),dtype=float)/4).imag)); assert len(w)==n==len(u); err=max(err,np.abs(w-u).max()); row.append((X/2,round(nz(w),5)))
    print(c['name'],"operator against reduction %.0e; (x, smallest non-zero eigenvalue):"%err,row); assert err<1e-11 and row[-1][1]<row[0][1]
print("ALL CHECKS PASSED")
