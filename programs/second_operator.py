# Second implementation of the operator, written separately from volume_tools.py and sharing no code with it. Spins doubled (tw). Q=sum eps(IJK) J_I.(J_J x J_K).
import itertools,math,json
import numpy as np
C=itertools.combinations
def perm_sign(q):
    inv=sum(1 for i in range(len(q)) for j in range(i) if q[j]>q[i]); return -1 if inv%2 else 1
def eps_of(v):
    out={}
    for a,b,c in C(range(len(v)),3):
        A,B,D=v[a],v[b],v[c]
        d=A[0]*B[1]*D[2]+A[1]*B[2]*D[0]+A[2]*B[0]*D[1]-A[2]*B[1]*D[0]-A[1]*B[0]*D[2]-A[0]*B[2]*D[1]
        out[(a,b,c)]=(d>0)-(d<0)
    return out
def tau_of(e,N): return {q:e[(q[0],q[1],q[2])]-e[(q[0],q[1],q[3])]+e[(q[0],q[2],q[3])]-e[(q[1],q[2],q[3])] for q in C(range(N),4)}
def T(t,q): return 0 if len(set(q))<len(q) else perm_sign(q)*t[tuple(sorted(q))]
# ---- spin-matrix operator on the M=0 space, then restriction to ker J+ (total spin 0)
def inv_op(tw,trip):
    """trip: dict (I,J,K)->coef ; returns Hermitian matrix/i (real antisymmetric A with Q=iA) on invariants"""
    N=len(tw); tot=sum(tw); assert tot%2==0
    def states(s): return [k for k in itertools.product(*[range(t+1) for t in tw]) if sum(k)==s]
    b0=states(tot//2); i0={k:n for n,k in enumerate(b0)}; b1=states(tot//2-1); i1={k:n for n,k in enumerate(b1)}
    m=lambda k,I:tw[I]/2-k[I]
    up=lambda k,I:math.sqrt(k[I]*(tw[I]+1-k[I]))            # J+ : k->k-1
    dn=lambda k,I:math.sqrt((k[I]+1)*(tw[I]-k[I]))          # J- : k->k+1
    P=np.zeros((len(b1),len(b0)))
    for k,n in i0.items():
        for I in range(N):
            if k[I]: l=list(k); l[I]-=1; P[i1[tuple(l)],n]+=up(k,I)
    G=P.T@P; w,U=np.linalg.eigh(G); B=U[:,w<1e-8*max(1,w[-1])]
    A=np.zeros((len(b0),len(b0)))
    # flip-flop: coefficient f(k) of (J_J^+J_K^- - J_J^-J_K^+)/2
    pair={}
    for (I,J,K),c in trip.items():
        if c:
            for a,b,d in ((I,J,K),(J,K,I),(K,I,J)):
                s=1
                if b>d: b,d,s=d,b,-1
                pair.setdefault((b,d),{}); pair[(b,d)][a]=pair[(b,d)].get(a,0)+s*c
    for (b,d),z in pair.items():
        for k,n in i0.items():
            f=sum(c*m(k,a) for a,c in z.items())/2
            if f==0: continue
            if k[b] and k[d]<tw[d]: l=list(k); l[b]-=1; l[d]+=1; A[i0[tuple(l)],n]+=f*up(k,b)*dn(k,d)
            if k[d] and k[b]<tw[b]: l=list(k); l[d]-=1; l[b]+=1; A[i0[tuple(l)],n]-=f*up(k,d)*dn(k,b)
    return B.T@A@B
def absspec(A): return np.sort(np.abs(np.linalg.eigvalsh(1j*A))) if len(A) else np.array([])
def kron_spec(tw,trip):   # brute force with full spin matrices, for tiny cases: cross-check of inv_op
    def sm(t):
        j=t/2; n=t+1; Z=np.diag([j-k for k in range(n)]).astype(complex); P=np.zeros((n,n),complex)
        for k in range(1,n): P[k-1,k]=math.sqrt(k*(t+1-k))
        return ((P+P.conj().T)/2,(P-P.conj().T)/2j,Z)
    N=len(tw); ops=[]
    for I in range(N):
        l=[]
        for a in range(3):
            M=np.eye(1,dtype=complex)
            for K in range(N): M=np.kron(M,sm(tw[K])[a] if K==I else np.eye(tw[K]+1))
            l.append(M)
        ops.append(l)
    J2=sum(sum(ops[I][a] for I in range(N))@sum(ops[I][a] for I in range(N)) for a in range(3)); w,U=np.linalg.eigh(J2); B=U[:,w<1e-8]
    Q=sum(c*s*ops[I][a]@ops[J][b]@ops[K][d] for (I,J,K),c in trip.items() if c for (a,b,d),s in (((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((2,1,0),-1),((1,0,2),-1)))
    M=B.conj().T@Q@B; assert np.linalg.norm(Q@B-B@M)<1e-9; return np.sort(np.abs(np.linalg.eigvalsh(M)))
def me(l,p,q,u,r): return .25*math.sqrt(max(0,((p+q+1)**2-l*l)*(l*l-(p-q)**2)*((u+r+1)**2-l*l)*(l*l-(u-r)**2)/(4*l*l-1)))
def nz(w): w=w[w>1e-7*max(1,w[-1])] if len(w) else w; return float(w[0]) if len(w) else None
# ---- exact reduction to the weight-d space; integer matrix 4R with X=2x : 4R = X*A2 + B4
def reduced(t,tw_small,small,P,L,dd):
    """entries of 4R as pair of integer matrices, monomial basis e_k, J-e_k=e_{k+1}, J+e_k=k(2j+1-k)e_{k-1}"""
    m=len(small); tot=sum(tw_small)-dd; assert tot%2==0; tot//=2
    def gen(i,left):
        if i==m:
            if left==0: yield ()
            return
        for k in range(max(0,left-sum(tw_small[i+1:])),min(tw_small[i],left)+1):
            for r in gen(i+1,left-k): yield (k,)+r
    bas=list(gen(0,tot)); ix={k:n for n,k in enumerate(bas)}; n=len(bas); A=[[0]*n for _ in range(n)]; B=[[0]*n for _ in range(n)]
    def jp(v,I): 
        o={}
        for k,c in v.items():
            if k[I]: q=k[:I]+(k[I]-1,)+k[I+1:]; o[q]=o.get(q,0)+c*k[I]*(tw_small[I]+1-k[I])
        return o
    def jm(v,I):
        o={}
        for k,c in v.items():
            if k[I]<tw_small[I]: q=k[:I]+(k[I]+1,)+k[I+1:]; o[q]=o.get(q,0)+c
        return o
    def z2(v,I): return {k:c*(tw_small[I]-2*k[I]) for k,c in v.items()}      # 2J_z
    def add(o,v,f):
        for k,c in v.items(): o[k]=o.get(k,0)+f*c
    s2=[(I,J,T(t,(small[I],small[J],P,L))) for I,J in C(range(m),2)]; s3=[(I,J,K,T(t,(small[I],small[J],small[K],L))) for I,J,K in C(range(m),3)]
    for k,col in ix.items():
        v={k:1}; a={}; b={}; Sp={}
        for I in range(m): add(Sp,jp(v,I),1)
        for I,J,c in s2:
            if c:
                add(a,jp(jm(v,J),I),c); add(a,jm(jp(v,J),I),-c)                # 2 W_z/i
                add(b,jm(z2(Sp,J),I),-c); add(b,z2(jm(Sp,J),I),c)              # 4*(-1/2)*(W^-/i) S+ with 2J_z
        for I,J,K,c in s3:
            if c:
                for p,q,r in ((I,J,K),(J,K,I),(K,I,J)): add(b,z2(jp(jm(v,r),q),p),c); add(b,z2(jm(jp(v,r),q),p),-c)
        for q,c in a.items():
            if c: A[ix[q]][col]+=c
        for q,c in b.items():
            if c: B[ix[q]][col]+=c
    return A,B
def degs(vals):   # exact degree and leading coefficient from values at 0,1,2,... (more points than the degree bound)
    d=list(vals); out=(-1,0)
    for m in range(len(vals)):
        if d[0]!=0: out=(m,d[0])
        d=[d[i+1]-d[i] for i in range(len(d)-1)]
    return out[0],out[1]/math.factorial(out[0]) if out[0]>=0 else 0
import os
def load():
    d=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"data","classes.json")))
    for cl in d.values():
        for c in cl: c["v"]=[tuple(x) for x in c["orbits"][0]["tangents"]]
    return d["5"],d["6"],d["7"]
