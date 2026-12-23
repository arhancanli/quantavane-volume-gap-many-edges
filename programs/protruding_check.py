"""Checks of Theorem 7 of the paper and of the lemmas in its proof (Sections 8.1 to 8.7).  Self-contained, standard library and numpy.  Spins, differences and l are passed doubled (integers).
1 the identities (exact fractions): (19) with degree and parity of A_e, the polynomial S(v), each with a control      2 functions outside a face as polynomials
3 random spins: dimensions, commuting projections, one face, the bounds of parts (ii), (iii), (iv), (vi)      4 the same quantities for the weights 1,3,1 (control)
5 the overlap on a plane, all singular values 0 or 1      6 the interpolation lemma and the tail bound"""
import itertools, math, random
import numpy as np
from fractions import Fraction as F
random.seed(4); lg = math.lgamma

# 1. exact identities
def poch(a, n): return math.prod((a+i for i in range(n)), start=F(1))
def quotient(x, y): n = int(x-y); return poch(y+1, n) if n >= 0 else 1/poch(x+1, -n)                        # x!/y! for an integer x-y
def A(e, al, be, s, n):                                                                                    # (al+1)_e 3F2(-e, e+al+be+1, -s; al+1, -n; 1)
    return sum((poch(F(-e), i)*poch(e+al+be+1, i)*poch(F(-s), i)/(poch(F(-n), i)*math.factorial(i))*poch(al+1+i, e-i) for i in range(e+1)), F(0))
def dual(e, al, be, s, n, shift=0):
    return (-1)**s*quotient(al+s, al+e)*quotient(be+n-s, be+e)*A(e, al, be, s, n) == (-1)**(n-e)*A(n-e, -be-n-1, -al-n-1+shift, s, n)
good = ctl = 0
for _ in range(60):
    n = random.randint(1, 6); e = random.randint(0, n-1); al = F(random.randint(0, 40), 7); be = F(random.randint(0, 40), 5)
    r = [dual(e, al, be, s, n) for s in range(n+1)]; assert all(r); good += n+1; ctl += not all(dual(e, al, be, s, n, 1) for s in range(n+1))
for _ in range(30):                                                                                        # total degree <= e and parity in (m_b, m_c)
    mu = F(random.randint(1, 6), 2); e = random.randint(0, int(2*mu)); j = F(random.randint(1, 20), 2); p = [F(random.randint(-9, 9), 3) for _ in range(4)]
    f = lambda b, c: A(e, j+b-mu, j-b-mu, mu+c, int(2*mu)); v = [f(p[0]+i*p[1], p[2]+i*p[3]) for i in range(e+2)]
    assert sum((-1)**i*math.comb(e+1, i)*v[i] for i in range(e+2)) == 0 and f(-p[0], -p[2]) == (-1)**e*f(p[0], p[2])
cs = low = 0
for M in range(1, 6):
    for D in (1, 3, 5):
        mu = F(M, 2); j = mu+F(D, 2); w = [F(1)]
        for i in range(M): m = i-mu; w.append(w[-1]*(j+m+1)*(mu-m)/((mu+m+1)*(j-m)))
        S = [sum(w[i]/(v-mu+i) for i in range(M+1)) for v in (i-j for i in range(int(2*j)+1))]; diff = lambda n: [sum((-1)**i*math.comb(n, i)*S[a+i] for i in range(n+1)) for a in range(len(S)-n)]
        assert not any(diff(D+1)); cs += 1; low += any(diff(D))
print("1 exact: identity (19) in %d points, control with a shifted parameter fails in %d of 60; S(v) of degree at most 2d in %d cases, and not less in %d" % (good, ctl, cs, low)); assert ctl > 50 and low == cs

# the box of the l_i for spins with doubled minima M and doubled differences d
def jacobi(M, d, w=1):
    l = d/2+np.arange(1, M+1); o = np.sqrt(((d/2+M+1)**2-l*l)*(l*l-d*d/4)/(4*l*l-1)); return w*(np.diag(o, 1)+np.diag(o, -1))
def kron3(a, b, c): return np.kron(np.kron(a, b), c)
class Box:
    def __init__(self, M, d, w=(1, 1, 1)):
        self.M, self.d = M, d; self.t = [2*a+b for a, b in zip(M, d)]; I = [np.eye(m+1) for m in M]; self.X = [jacobi(*q) for q in zip(M, d, w)]
        self.Z = kron3(self.X[0], I[1], I[2])+kron3(I[0], self.X[1], I[2])+kron3(I[0], I[1], self.X[2])
        self.l = 2*np.array(list(itertools.product(*[range(m+1) for m in M])))+np.array(d); self.k = (self.l.sum(1)[:, None]-2*self.l)//2; self.odd = (self.l.sum(1)//2) % 2 == 1
        self.nodes = (self.k >= 0).all(1); self.out = [f for f in range(3) if self.t[f] > sum(d)-d[f]]; self.N = [(self.t[f]-sum(d)+d[f])//2-1 for f in range(3)]
        self.closed = lambda half: all((self.k[half][:, f] % 2 == 1).all() for f in self.out); self.E = sum(m*m/4/(e+1) for m, e in zip(M, d))
        whole = [f for f in range(3) if self.t[f] % 2 == 0]; self.a = whole[0] if len(whole) == 1 else None; self.mixed = self.a in self.out and len(self.out) > 1; self.int = sum(M) % 2 == 0
def singular(A): return np.linalg.svd(A, compute_uv=False) if min(A.shape) else np.zeros(0)
def least(A): s = singular(A); s = s[s > 1e-7]; return s.min() if len(s) else math.inf
def multiplicities(M):                                                                                     # of the total spins (doubled) in mu_1 x mu_2 x mu_3
    c = {0: 1}
    for m in M:
        n = {}
        for J, a in c.items():
            for q in range(abs(J-m), J+m+1, 2): n[q] = n.get(q, 0)+a
        c = n
    return c
def dimension(M, N): return sum(v for J, v in multiplicities(M).items() if J >= abs(sum(M)-2*N) and (J-sum(M)+2*N) % 4 == 0 or J >= 0 > sum(M)-2*N and J < 2*N-sum(M) and (J-sum(M)+2*N) % 4 == 0)
def common(M, d, a, b):                                                                                    # the number I
    c = 3-a-b; e0 = (M[c]-(M[a]+d[a]-M[b]-d[b]))//2; r = 0
    for J in range(abs(M[a]-M[b]), M[a]+M[b]+1, 2):
        q = (J-M[c]-d[c])//2-1; r += sum(1 for i in range(M[c]+1) if abs(i-e0) <= q and (i-e0-q) % 2 == 0)
    return r
def draw(top, size, far):
    while True:
        M = [random.randint(1, top) for _ in range(3)]; d = [random.randint(0, far) for _ in range(3)]
        if sum(d) % 2 == 0 and math.prod(m+1 for m in M) <= size:
            t = [2*a+b for a, b in zip(M, d)]
            if any(t[f] > sum(d)-d[f] for f in range(3)): return M, d

# 2. the functions on the nodes outside a face are s_f sqrt(W_f) times polynomials
worst = cs = 0
while cs < 12:
    B = Box(*draw(3, 48, 6)); V = []
    for X, M in zip(B.X, B.M): e, U = np.linalg.eigh(X); assert np.abs(e-np.arange(-M, M+1, 2)).max() < 1e-9; V.append(U)
    m = np.array(list(itertools.product(*[np.arange(-M, M+1, 2)/2 for M in B.M]))); U = kron3(*V); f = B.out[0]; W = np.zeros(len(m))
    for i in range(3): mu = B.M[i]/2; j = mu+B.d[i]/2; W += [(-1 if i == f else 1)*(lg(j+x+1)+lg(j-x+1))-lg(mu+x+1)-lg(mu-x+1) for x in m[:, i]]
    W = np.exp((W-W.max())/2)*(-1)**np.rint(B.M[f]/2-m[:, f])
    for sel, N in (((B.k[:, f] < 0) & (B.k[:, f] % 2 != 0), B.N[f]), ((B.k[:, f] < 0) & (B.k[:, f] % 2 == 0), B.N[f]-1)):
        if not sel.any(): continue
        P = np.array([W*m[:, 0]**a*m[:, 1]**b*m[:, 2]**c for a, b, c in itertools.product(*[range(M+1) for M in B.M]) if a+b+c <= N and (N-a-b-c) % 2 == 0]).T
        q, s, _ = np.linalg.svd(P, full_matrices=False); q = q[:, s > 1e-10*s[0]]; T = (U*np.sign(U[0]))[sel].T; assert q.shape[1] == sel.sum() == P.shape[1]
        worst = max(worst, np.abs(T-q@(q.T@T)).max())
    cs += 1
print("2 functions outside a face: %d faces, polynomials of degree N_f and N_f-1, largest residual %.0e" % (cs, worst)); assert worst < 1e-8

# 3. random spins
gam = lambda x: math.exp(lg(x+1)-lg(x+.5))
def study(B, record):
    top = max(B.d)/2; H = sum(1/r for r in range(1, sum(B.M)//2+1))
    h = next((h for h in (B.odd, ~B.odd) if B.closed(h)), None) if not B.mixed else next(h for h in (B.odd, ~B.odd) if all((B.k[h][:, f] % 2 == 1).all() for f in B.out if f != B.a))
    S = B.nodes & h; T = B.nodes & ~h
    if not S.any() or not T.any(): return
    Z = B.Z[np.ix_(T, S)]; s = least(Z); D = np.array([2*math.sqrt(gam((sum(l)/2+1)/2)*math.prod(gam(max(x, 0)/2) for x in k)) for l, k in zip(B.l, B.k)]); lam = least(Z*D[T][:, None]*D[S]/2)
    if s == math.inf: return
    size = max(math.sqrt(3)/2, .36*top); q = len(B.out); record("|lambda| against sigma", lam/(size*s))
    if not B.mixed and B.int: record("(ii)", lam/(size*math.exp(-B.E)/math.sqrt(q)))
    if not B.mixed and not B.int: record("closed, half-odd", s)
    if B.mixed and B.int: record("(iii)", lam/(size*math.exp(-2*B.E)/math.sqrt(2*H*H+3.8)))
    if B.mixed and not B.int and all(B.M[B.a]+B.M[g] <= B.M[3-B.a-g]+B.d[3-B.a-g] for g in B.out if g != B.a): record("(iv)", s)
    if not B.mixed and max(B.M) <= 3: record("(vi)", s*math.sqrt(q))
    if B.int:
        w, U = np.linalg.eigh(B.Z); K0 = U[:, abs(w) < 1e-7]; P = {}; one = []
        for f in B.out:
            half = B.k[:, f] % 2 == 1; Hf = B.k[:, f] >= 0; sf = least(B.Z[np.ix_(Hf & ~half, Hf & half)]); one.append(sf)
            if sf < math.inf:
                record("one face", sf/math.exp(-B.E)); DD = sum(B.M)-B.N[f]-2
                if DD >= 0 and max(B.M) >= 8*(DD+1)**2: record("few levels", sf*2**DD*math.sqrt(3))
            A = K0[half & (B.k[:, f] < 0)].T; u, r, _ = np.linalg.svd(A, full_matrices=False); u = K0@u[:, r > 1e-8]; P[f] = u; record("dimension of V_f", 1 if u.shape[1] == dimension(B.M, B.N[f]) else 0)
        if not B.mixed: record("several faces", s*math.sqrt(q)/min(2, min(one)))
        for a, b in itertools.combinations(B.out, 2):
            if (B.d[a]-B.d[b]) % 2 == 0: c = singular(P[a].T@P[b]); record("commuting", 1 if np.minimum(c, abs(c-1)).max(initial=0) < 1e-7 and (c > .5).sum() == common(B.M, B.d, a, b) else 0)
def run(count, w, top, size, far):
    tab = {}
    def record(name, x): r = tab.setdefault(name, [0, math.inf, 0]); r[0] += 1; r[1] = min(r[1], x); r[2] += x < 1-1e-9
    for _ in range(count): study(Box(*draw(top, size, far), w), record)
    return tab
tab = run(420, (1, 1, 1), 6, 100, 9)
few = {}                                                                                                   # large mu_f and D_f = 0: one level is left inside
for M in ((8, 1, 1), (9, 2, 1), (10, 1, 1), (12, 2, 2)):
    for dg, dh in ((9, 9), (11, 8), (14, 10)):
        N = sum(M)-2; df = dg+dh+2*N+2-2*M[0]                                                               # axes f, g, h
        if sum(M) % 2 == 0 and df >= 0 and (df+dg+dh) % 2 == 0:
            B = Box(M, (df, dg, dh)); half = B.k[:, 0] % 2 == 1; Hf = B.k[:, 0] >= 0; few[M, dg, dh] = least(B.Z[np.ix_(Hf & ~half, Hf & half)])*math.sqrt(3)
print("3 random spins, value divided by the bound (number, smallest): "+", ".join("%s %d, %.3f" % (k, v[0], v[1]) for k, v in tab.items())); print("  faces that leave one level: %d, smallest value/bound %.3f" % (len(few), min(few.values())))
assert not any(v[2] for v in tab.values()) and min(few.values()) >= 1 and all(k in tab for k in ("(ii)", "(iii)", "(iv)", "(vi)", "commuting", "several faces", "one face"))
# 4. control
bad = run(150, (1, 3, 1), 6, 100, 9); names = ("commuting", "(iv)", "dimension of V_f"); print("4 control, weights 1,3,1: violations "+", ".join("%s %d of %d" % (k, bad[k][2], bad[k][0]) for k in names if k in bad)); assert bad["commuting"][2] > 0 and bad["dimension of V_f"][2] > 0

# 5. the overlap on the plane m_i = -(m_x+m_h) with m_i half-way: 1/Gamma continues b_i, and r_i is a product of gamma functions
def rg(x): return 0. if x <= 0 and x == int(x) else 1/math.gamma(x)
def bb(mu, m): return rg(mu+1+m)*rg(mu+1-m)*math.gamma(mu+1)**2
def rr(j, m): return math.gamma(j+1+m)*math.gamma(j+1-m)/math.gamma(j+1)**2
dist = cs = neg = 0
while cs < 60:
    mh, ma, mg = random.randint(1, 4)/2, random.randint(2, 14)/2, random.randint(2, 14)/2; x = random.randint(0, 2); dh = ma+mg-mh-1-x
    if dh < 0 or 2*(ma+mg+mh) % 2 != 1: continue
    tot = int(2*(ma+mg-dh-1)); Na = random.randint(0, tot); Ng = tot-Na; da = random.randint(0, 12); dg = da-(Na-2*ma+dh+1)
    if dg < 0 or 2*dg % 2 != 1: continue
    i = 0 if ma >= mg+mh-.5 or mg < ma+mh-.5 else 1; mu, d = (ma, mg), (da, dg); y = 1-i
    Q = [(u-mu[y], v-mh) for u in range(int(2*mu[y])+1) for v in range(int(2*mh)+1)]; pt = [((-(u+v), u) if i == 0 else (u, -(u+v)), v) for u, v in Q]
    b = [[bb(mu[s], p[s]) for p, _ in pt] for s in (0, 1)]; r = [[rr(mu[s]+d[s], p[s]) for p, _ in pt] for s in (0, 1)]; wh = np.array([bb(mh, v)*rr(mh+dh, v) for _, v in pt]); b, r = np.array(b), np.array(r)
    Wa, Wg = b[0]/r[0]*b[1]*r[1]*wh, b[1]/r[1]*b[0]*r[0]*wh; ov = np.array([(-1)**round(mh-v) for _, v in pt])*b[0]*b[1]*wh
    mon = lambda N: np.array([[(u/mu[y])**p*(v/mh)**q for u, v in Q] for p in range(int(2*mu[y])+1) for q in range(int(2*mh)+1) if p+q <= N and (N-p-q) % 2 == 0])
    P, R = mon(Na), mon(Ng); Ga, Gg = P*Wa@P.T, R*Wg@R.T
    if min(np.linalg.eigvalsh(Ga)[0]/np.trace(Ga), np.linalg.eigvalsh(Gg)[0]/np.trace(Gg)) < 1e-9: continue
    C = np.linalg.solve(np.linalg.cholesky(Ga), P*ov@R.T); C = np.linalg.solve(np.linalg.cholesky(Gg), C.T); s = singular(C); dist = max(dist, np.minimum(s, abs(s-1)).max()); cs += 1; neg += min(Wa.min(), Wg.min()) < 0
print("5 overlap on the plane: %d cases (%d with some negative weights), distance of the singular values from 0 and 1 at most %.0e" % (cs, neg, dist)); assert dist < 1e-5

# 6. tail bound and interpolation
tail = worst = 0; hmin = 9
for mu in (.5, 1, 4.5, 20, 100):
    for d in (0, .5, 3, 100):
        for sign in (1, -1):
            om = lambda x: math.exp(2*lg(mu+1)-lg(mu+1+x)-lg(mu+1-x)+sign*(lg(mu+d+1+x)+lg(mu+d+1-x)-2*lg(mu+d+1))); lo, hi = 0, mu
            if om(mu) < .5:
                for _ in range(30): lo, hi = ((lo+hi)/2, hi) if om((lo+hi)/2) >= .5 else (lo, (lo+hi)/2)
                h = lo
            else: h = mu
            hmin = min(hmin, h/math.sqrt(mu)); tail = max(tail, max(om(x)/(4*2**(-x/h)) for x in np.linspace(0, mu+.5, 40)))
            for N in (0, 2):
                for rho in (h/4, h):
                    if 2*rho >= N+1:
                        pts = lambda c, s: np.array([v+s for v in range(-int(c)-2, int(c)+3) if abs(v+s) <= c]); a, b = pts(rho, 0), pts(mu+.5, .5); V = lambda p: np.polynomial.legendre.legvander(p/rho, N)
                        worst = max(worst, singular(np.sqrt([om(x) for x in b])[:, None]*V(b)@np.linalg.pinv(V(a)))[0]**2/(16.**(N+2)*(12*(N+1))**(2*N+1)))
print("6 smallest h/sqrt(mu) %.3f (at least 1/2), largest weight/(tail bound) %.3f, largest sum/(K sum) %.0e" % (hmin, tail, worst)); assert hmin >= .5 and tail <= 1+1e-9 and worst <= 1
print("ALL CHECKS PASSED")
