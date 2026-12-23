"""Checks of Theorem 6 (cubic vertex, families of spins) and of Section 7 of the paper.
Self-contained, standard library and numpy.  Spins are passed doubled (integers), as three pairs ((j1,j1'),(j2,j2'),(j3,j3')), one for each axis.
1 the half-turn, on the fifteen numbers tau (integers) and as an identity of matrices      2 the spectrum of X, its first components, the function D
3 the operator from spin matrices against the factorisation, for the cubic vertex, class 6.14 and class 6.26
4 Theorem 6 on a grid and for random spins, with the steps of its proof      5 the weights 1,2,1 of class 6.26      6 numerical values"""
import itertools, math, random
import numpy as np
random.seed(1); np.seterr(all="ignore")                # some BLAS libraries give empty warnings; finite() looks at the numbers themselves
def finite(M): assert np.isfinite(M).all(); return M
CUBIC = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0), (0, -1, 0), (0, 0, -1)]                                  # edges 1,...,6
C614 = [(13, -16, -19), (19, 19, 9), (19, 19, 18), (19, -7, -19), (8, 12, -8), (-16, 1, -8)]                  # Table 1
C626 = [(-1, -20, 0), (13, 11, 9), (4, -11, -7), (-4, 0, 19), (-7, 9, -15), (-11, 2, -15)]

# ---- signs and spin matrices
def det(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def signs(tan): return {t: (lambda d: (d > 0)-(d < 0))(det(*(tan[i] for i in t))) for t in itertools.permutations(range(6), 3)}
def tau(c): return {q: c[q[0], q[1], q[2]]-c[q[0], q[1], q[3]]+c[q[0], q[2], q[3]]-c[q[1], q[2], q[3]] for q in itertools.permutations(range(6), 4)}
def spin(t):
    m = t/2-np.arange(t+1); p = np.diag(np.sqrt(t/2*(t/2+1)-m[1:]*(m[1:]+1)), 1); return [(p+p.T)/2, (p-p.T)/2j, np.diag(m)]
class Inv:
    """the invariants of six spins in the tensor product, and triple products on them"""
    def __init__(self, tj):
        self.dim = [t+1 for t in tj]; self.s = [spin(t) for t in tj]; n = int(np.prod(self.dim)); w = np.zeros(1)
        for t in tj: w = (w[:, None]+np.arange(t, -t-1, -2)[None, :]).ravel()
        I = np.nonzero(w == 0)[0]; E = np.zeros((n, len(I))); E[I, range(len(I))] = 1
        up = sum(self.act(k, 0, E)+1j*self.act(k, 1, E) for k in range(6)); keep = np.nonzero(w == 2)[0]
        u, s, vh = np.linalg.svd(up[keep]); r = int((s > 1e-9).sum()); self.H = finite(E@vh[r:].conj().T)
    def act(self, k, c, V):
        L = int(np.prod(self.dim[:k])); W = V.reshape(L, self.dim[k], -1); return np.einsum("ab,lbr->lar", self.s[k][c], W).reshape(V.shape)
    def triple(self, coef):                    # sum of coef(IJK) J_I.(J_J x J_K), I < J < K, as a matrix on the invariants
        Q = 0
        for t in itertools.combinations(range(6), 3):
            if coef[t]:
                for (x, y, z), e in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
                    Q = Q+coef[t]*e*self.act(t[0], x, self.act(t[1], y, self.act(t[2], z, self.H)))
        return finite(self.H.conj().T@Q)
    def square(self, A):                       # total spin squared of the edges in A
        V = [sum(self.act(k, c, self.H) for k in A) for c in range(3)]; return finite(sum(v.conj().T@v for v in V))

# ---- the factorisation: D (w1 X1 + w2 X2 + w3 X3) D / 4, block with rows sigma even and columns sigma odd
def gam(x): return math.exp(math.lgamma(x+1)-math.lgamma(x+.5))
def D2(l): s = sum(l); return 4*gam((s/2+1)/2)*gam((s-2*l[0])/4)*gam((s-2*l[1])/4)*gam((s-2*l[2])/4)           # l doubled
def xel(p, l): s = p[0]+p[1]+2; d = p[0]-p[1]; return math.sqrt((s*s-l*l)*(l*l-d*d)/(l*l-1))/4                  # element of X between l-1 and l, l doubled
def Xmat(p): o = [xel(p, l) for l in range(abs(p[0]-p[1])+2, p[0]+p[1]+1, 2)]; return np.diag(o, 1)+np.diag(o, -1)
def nodes(P):
    R = list(itertools.product(*[range(abs(a-b), a+b+1, 2) for a, b in P])); assert all(sum(l) % 2 == 0 for l in R)
    return R, [l for l in R if 2*max(l) <= sum(l)]
def parity(l): return sum(l)//2 % 2
def block(P, w=(2, 2, 2)):
    R, O = nodes(P); T = {}; S = {}; g = {l: math.sqrt(D2(l)) for l in O}
    for l in O: h = S if parity(l) else T; h[l] = len(h)
    B = np.zeros((len(T), len(S))); X = [{l: xel(P[i], l) for l in range(abs(P[i][0]-P[i][1])+2, sum(P[i])+1, 2)} for i in range(3)]
    for l in O:
        for i in range(3):
            m = l[:i]+(l[i]-2,)+l[i+1:]
            if m in g: a, b = (l, m) if m in S else (m, l); B[T[a], S[b]] = g[l]*w[i]*X[i][l[i]]*g[m]/4
    return B, S, T, set(O), set(R)
def singular(B): return np.linalg.svd(B, compute_uv=False) if min(B.shape) else np.zeros(0)
def modulus(B): s = singular(B); return np.sort(np.concatenate([s, s, np.zeros(sum(B.shape)-2*len(s))]))
def least(B): s = singular(B); s = s[s > 1e-9*max(1, s.max())] if len(s) else s; return s.min() if len(s) else None

# 1. the half-turn
c = signs(CUBIC); t = tau(c); assert all(t[0, 1, 2, w] == 2 and t[w-3, 3, 4, 5] == t[0, 3, 4, 5] for w in (3, 4, 5))
turned = {q: v*(-1 if sum(i < 3 for i in q) == 2 else 1) for q, v in t.items()}
two = {k: 0 for k in itertools.permutations(range(6), 3)}                                                     # the function c of Lemma 21
for i in range(3):
    for y in ((i+1) % 3, (i+1) % 3+3):
        a = (i, i+3, y)
        for p, e in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)): two[tuple(a[k] for k in p)] = 2*e
assert tau(two) == turned; err = 0; sets = [((1, 1), (2, 1), (2, 1)), ((2, 1), (1, 1), (1, 2)), ((1, 2), (3, 1), (2, 1)), ((2, 2), (2, 1), (1, 2)), ((3, 1), (1, 3), (2, 2))]
for P in sets:
    V = Inv([p[0] for p in P]+[p[1] for p in P]); w, W = np.linalg.eigh(V.square((0, 1, 2))); k = np.round(np.sqrt(4*w+1)-1).astype(int)
    U = (W*(-1.)**((k-k.min())//2))@W.conj().T; err = max(err, np.abs(U@V.triple(c)@U.conj().T-V.triple(two)).max())
print("1 half-turn: the fifteen numbers tau agree; U Q U^-1 = 2(Q1+Q2+Q3) on the invariants of %d spin sets, largest difference %.0e" % (len(sets), err)); assert err < 1e-9
# 2. X, the vectors v_m, D
e1 = max(np.abs(np.linalg.eigvalsh(Xmat((p, q)))-np.arange(-min(p, q), min(p, q)+1, 2)).max() for p in range(1, 25) for q in range(1, 25))
e2 = max(np.abs(np.abs(np.linalg.eigh(Xmat((p, p)))[1][0])*math.sqrt(p+1)-1).max() for p in range(1, 40))
e3 = max(abs(gam(x/2)*gam((x-1)/2)/(x/2)-1) for x in range(1, 400)); g = [gam(x/2) for x in range(5)]
one = 16*g[4]*g[1]**3*g[3]*g[2]*g[0]**2; two_ = 16*g[3]*g[0]*g[1]**2*g[2]*g[1]*g[0]**2; h = math.sqrt(1+math.pi**2/3)
print("2 spectrum of X %.0e, |v_m(0)|(2j+1)^(1/2) = 1 up to %.0e, gamma(x)gamma(x-1/2) = x up to %.0e; products of the bounds for D^2: %.12f, %.12f (8 and 3)" % (e1, e2, e3, one, two_))
assert max(e1, e2, e3, abs(one-8), abs(two_-3)) < 1e-9 and math.sqrt(8)/h > 1.365 and math.sqrt(3)/h > .836 and 4/math.pi/math.sqrt(12)*2/h > .35
# 3. spin matrices against the factorisation
def spectrum(tan, tj): return np.sort(np.abs(np.linalg.eigvalsh(Inv(tj).triple(signs(tan)))))
def rand(top, size):
    while True:
        P = tuple((random.randint(1, top), random.randint(1, top)) for _ in range(3))
        if sum(map(sum, P)) % 2 == 0 and np.prod([(a+1)*(b+1) for a, b in P]) <= size and nodes(P)[1]: return P
err = [0, 0, 0]; t614 = tau(signs(C614))
perm = next(p for p in itertools.permutations(range(6)) for e in (1, -1) if all(t614[tuple(p[i] for i in q)] == e*turned[q] for q in itertools.combinations(range(6), 4)))
for n in range(25):
    P = rand(5, 900); tj = [p[0] for p in P]+[p[1] for p in P]; f = modulus(block(P)[0]); err[0] = max(err[0], np.abs(spectrum(CUBIC, tj)-f).max())
    u = [0]*6
    for i in range(6): u[perm[i]] = tj[i]
    if n < 8: err[1] = max(err[1], np.abs(spectrum(C614, u)-f).max())
    (a, b, d) = P; err[2] = max(err[2], np.abs(spectrum(C626, [a[0], b[0], a[1], b[1], d[0], d[1]])-modulus(block(P, (2, 4, 2))[0])).max())
print("3 spin matrices against (1/2) D (X1+X2+X3) D: cubic vertex, 25 spin sets, %.0e; class 6.14, 8 sets, %.0e; class 6.26 against (1/2) D (X1+2X2+X3) D, 25 sets, %.0e" % tuple(err)); assert max(err) < 1e-9
# 4. Theorem 6
def parts(P):
    """the parts of the theorem that apply, with their bounds, and the half S of the proof (parity of sigma, None for (vi))"""
    d = [abs(a-b) for a, b in P]; t = [a+b for a, b in P]; mu = sum(min(p) for p in P); whole = mu % 2 == 0; odd = [i for i in range(3) if t[i] % 2]; out = []
    tri = [t[i] <= sum(d)-d[i] for i in range(3)]; r8 = math.sqrt(8); r3 = math.sqrt(3)
    if d == [0, 0, 0]: out.append(("i", r8/h if whole else r8/2, 1))
    if any(p == (1, 1) for p in P): out.append(("ii", r3/h, 0 if odd else 1))
    if not odd and not whole: out.append(("iii", r8/2, 1))
    if not odd and 0 in d: out.append(("iv", r8/h, 1))
    if odd:
        a = ({0, 1, 2}-set(odd)).pop(); b, e = odd
        if tri[a] and (not whole or d[a] == 0): out.append(("v", r3/h if whole else r3/2, 0))
        if tri[b] and tri[e] and not whole: out.append(("v'", r3/2, 1))
        open_ = (t[a] > d[b]+d[e] and not (tri[b] and tri[e])) if not whole else (t[a] > d[b]+d[e] or (d[a] > 0 and not (tri[b] and tri[e])))
    else: open_ = whole and min(d) >= 2 and not all(tri)
    if all(tri) and whole: out.append(("vi", r3, None))
    assert open_ == (not out)                  # the sets (O1) and (O2) of the paper are exactly the rest
    return out, ("O2" if odd else "O1") if open_ else None
tab = {}; small = {}; cnt = {}
def test(P, grid):
    B, S, T, O, R = block(P); v = least(B)
    if v is None: return
    out, op = parts(P); d = max(abs(a-b) for a, b in P)/2; key = op or "covered"
    if grid:
        m = max(max(p) for p in P); cnt[key] = cnt.get(key, 0)+1
        if v < small.get((key, m), (9e9,))[0]-1e-9: small[key, m] = (v, P)
    for name, bound, par in out:
        r = tab.setdefault(name, [0, 9e9, bound]); r[0] += 1; r[1] = min(r[1], v/bound); assert v >= bound and v >= .35*d
        if par is None: assert O == R
        else:                                  # S is closed, Q has no kernel on S
            half = S if par else T; near = {l[:i]+(l[i]+e,)+l[i+1:] for l in half for i in range(3) for e in (-2, 2)} & R
            assert near <= O and np.linalg.matrix_rank(B, tol=1e-9*max(1, np.abs(B).max())) == len(half)
            assert min(map(D2, half))*min(map(D2, near)) > (8 if len({sum(p) % 2 for p in P}) == 1 and sum(P[0]) % 2 == 0 else 3)-1e-9
pairs = [(i, j) for i in range(1, 7) for j in range(1, i+1)]
for P in itertools.combinations_with_replacement(pairs, 3):
    if sum(map(sum, P)) % 2 == 0: test(P, True)
total = sum(cnt.values()); n = 0
while n < 1500:
    mu = [random.randint(1, 8) for _ in range(3)]; d = [random.choice((0, random.randint(0, 14), random.randint(0, 200))) for _ in range(3)]
    if sum(d) % 2 or (mu[0]+1)*(mu[1]+1)*(mu[2]+1) > 300: continue
    test(tuple((m+e, m) for m, e in zip(mu, d)), False); n += 1
print("4 Theorem 6: all %d spin sets with 2j <= 6 and Q not 0, up to symmetry (covered %d, open (O1) %d, (O2) %d), and 1500 random ones with differences up to 100;" % (total, cnt["covered"], cnt["O1"], cnt["O2"]))
print("  part: number of sets, smallest |lambda|/bound: "+", ".join("(%s) %d, %.2f" % (k, tab[k][0], tab[k][1]) for k in ("i", "ii", "iii", "iv", "v", "v'", "vi")))
assert (total, cnt["covered"], cnt["O1"], cnt["O2"]) == (901, 486, 25, 390)
# 5. equal weights and the weights 1,2,1 at the spins of Theorem 15
row = []
for n in range(4, 21):
    P = ((2, 1), (n-1, n-2), (n, n)); assert parts(P)[1] == "O2"
    if n % 2 == 0:
        for w in ((1, 1, 1), (1, 2, 1)): assert all(sum(a*b for a, b in zip(w, m)) % 2 for m in itertools.product(*[range(-min(p), min(p)+1, 2) for p in P]))
    if n in (8, 12, 20): row.append((n, least(block(P)[0]), least(block(P, (2, 4, 2))[0])))
print("5 spins (1, 1/2; (n-1)/2, (n-2)/2; n/2, n/2) with equal weights and with 1,2,1: "+"; ".join("n = %d: %.3f and %.2g" % r for r in row))
assert ["%.3f %.2g" % r[1:] for r in row] == ["2.669 0.093", "3.526 0.0071", "5.083 3.5e-05"]
# 6. the numerical values printed in the paper; they are not part of a proof
low = [min(small.get((k, m), (9e9, None)) for k in ("covered", "O1", "O2")) for m in range(1, 7)]
print("6 numerical: smallest non-zero |lambda| with largest spin j, 2j = 1,...,6: "+", ".join("%.3f" % v for v, _ in low)); assert " ".join("%.3f" % v for v, _ in low) == "2.449 1.220 1.436 1.708 1.963 2.207"
assert low[1][1] == ((1, 1), (2, 1), (2, 1)) and abs(low[1][0]**2-(37-2*math.sqrt(241))/4) < 1e-9 and all(low[m-1][1] == ((2, 1), (m-1, m-2), (m, m)) for m in (4, 5, 6)) and low[2][1] == ((2, 1), (2, 1), (3, 3))
print("ALL CHECKS PASSED")
