"""Second, separately written count: sign vectors by one-element extension (numbers only), orbits and classes of tau by hashing
(64-bit hashes with random weights, so a coincidence is improbable but not excluded), merging, half-spaces."""
import time
from second_operator import *
t0=time.time()
def tables(N,r):
    S=list(C(range(N),r)); ix={s:i for i,s in enumerate(S)}; pr=np.array(list(itertools.permutations(range(N))),dtype=np.int8)
    P=np.zeros((len(pr),len(S)),dtype=np.int16); G=np.zeros((len(pr),len(S)),dtype=np.int8); lut=np.full((N,)*r,-1,dtype=np.int16)
    for s in S:
        for q in itertools.permutations(s): lut[q]=ix[s]
    for i,s in enumerate(S):
        co=[pr[:,a] for a in s]; P[:,i]=lut[tuple(co)]; inv=np.zeros(len(pr),dtype=np.int8)
        for a in range(r):
            for b in range(a+1,r): inv+=(co[a]>co[b])
        G[:,i]=1-2*(inv%2)
    return S,P,G
rng=np.random.default_rng(7)
def canon(a,P,G,w):   # exact orbit key: hash with fixed random odd 62-bit weights, and stabiliser counted by hash (collision prob ~ 1e-12)
    O=np.zeros(len(P),dtype=np.int64)
    for i in range(len(a)): O+=w[i]*(a[P[:,i]]*G[:,i]).astype(np.int64)
    st=int((O==O[0]).sum()+(-O==O[0]).sum()); return min(int(O.min()),int((-O).min())),2*len(P)//st
def ext_count(e,n):   # number of one-element extensions, own backtracking with 3-term Grassmann-Pluecker relations on all 5-subsets containing the new element
    pairs=[(i,j) for j in range(n) for i in range(j)]; x={}
    def ok(i,j):       # check 5-sets {a,b,i,j,new}, a<b<i
        for a,b in C(range(i),2):
            q=(a,b,i,j)
            # relation with pivot = new: [n ab][n ij]-[n ai][n bj]+[n aj][n bi]
            u,v,w=x[a,b]*x[i,j],-x[a,i]*x[b,j],x[a,j]*x[b,i]
            if u==v==w: return False
            for p in q:  # pivot p, others c<d<f and new: [p c d][p f n]-[p c f][p d n]+[p c n][p d f]
                c,d,f=[y for y in q if y!=p]; g=lambda y,z:perm_sign((p,y,z))*e[tuple(sorted((p,y,z)))]; h=lambda y:(x[p,y] if p<y else -x[y,p])
                u,v,w=g(c,d)*h(f),-g(c,f)*h(d),h(c)*g(d,f)
                if u==v==w: return False
        return True
    def rec(k):
        if k==len(pairs): return 1
        s=0
        for v in (1,-1):
            x[pairs[k]]=v
            if ok(*pairs[k]): s+=rec(k+1)
        del x[pairs[k]]; return s
    return rec(0)
def half(v):
    for a,b in C(range(len(v)),2):
        A,B=v[a],v[b]; n=(A[1]*B[2]-A[2]*B[1],A[2]*B[0]-A[0]*B[2],A[0]*B[1]-A[1]*B[0]); s=[sum(x*y for x,y in zip(n,v[i])) for i in range(len(v)) if i not in (a,b)]
        if min(s)>0 or max(s)<0: return True
    return False
def reduce_edges(t,N):
    ed=list(range(N)); again=True
    while again:
        again=False
        for a,b in C(ed,2):
            o=[i for i in ed if i not in (a,b)]
            if all(T(t,(a,b,i,j))==0 for i,j in C(o,2)) and all(T(t,(a,)+q)==T(t,(b,)+q) for q in C(o,3)): ed.remove(b); again=True; break
    return ed
S4,P4,G4=tables(4,3)
total=sum(ext_count(dict(zip(S4,s)),4) for s in itertools.product((1,-1),repeat=4)); print("one-element extensions of four edges:",total); assert total==384
want={5:(384,4,4,3,23808),6:(23808,32,31,16,3486720),7:(3486720,381,365,135,None)}
for N,cl in zip((5,6,7),load()):
    S3,P3,G3=tables(N,3); S_4,PQ,GQ=tables(N,4); w3=rng.integers(1,2**55,len(S3))*2+1; w4=rng.integers(1,2**55,len(S_4))*2+1; keys={}; tk={}; ex=hs=0; ty={}
    for c in cl:
        for o in c["orbits"]:
            e=eps_of(o["tangents"]); k,z=canon(np.array([e[s] for s in S3],dtype=np.int64),P3,G3,w3); assert k not in keys and z==o["size"]; keys[k]=z; hs+=half(o["tangents"]); t=tau_of(e,N)
            tk.setdefault(canon(np.array([t[s] for s in S_4],dtype=np.int64),PQ,GQ,w4)[0],set()).add(c["name"]); assert (4 in map(abs,t.values()))!=half(o["tangents"])
            if N<7: ex+=z*ext_count(e,N)
        m=len(reduce_edges(t,N)); ty[m]=ty.get(m,0)+1
    assert all(len(v)==1 for v in tk.values()); r=(sum(keys.values()),len(keys),len(tk),hs,ex if N<7 else None); print(N,"edges: sign vectors",r[0],"orbits",r[1],"classes of tau",r[2],"orbits in a half-space",r[3],"one-element extensions",r[4],"classes by number of edges after merging",dict(sorted(ty.items())),"%.0f s"%(time.time()-t0),flush=True); assert r==want[N]
print("ALL CHECKS PASSED")
