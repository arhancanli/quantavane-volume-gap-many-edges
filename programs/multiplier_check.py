"""Checks of Section 8.8 of the paper: the multiplier identity, Theorem 41, Corollary 42 and Theorem 7 (vii).  Self-contained, standard library and numpy.
1 the identity in exact fractions, with a control      2 the condition on the spins and the example, exact      3 the example against the smallest eigenvalue, exact for n = 1, 2
4 the theorem at random spins, against singular values and eigenvalues in floating point"""
import itertools, math, random
import numpy as np
from fractions import Fraction as F
random.seed(2); H = F(1, 2)
def sq(d, t, l): return 0 if l == d or l == t+1 else ((t+1)**2-l*l)*(l*l-d*d)/(4*l*l-1)           # x(l)^2, the element between l-1 and l
def bend(d, t, l): return 2*sq(d, t, l)-2*sq(d, t, l+1)                                                # e(l)
def k(l, f): return sum(l)-2*l[f]
def box(d, t): return list(itertools.product(*[[a+i for i in range(int(b-a)+1)] for a, b in zip(d, t)]))
def around(l, R):
    for i in range(3):
        for e in (1, -1):
            m = l[:i]+(l[i]+e,)+l[i+1:]
            if m in R: yield m, (i, max(l[i], m[i]))
def halves(d, t):
    """the closed halves of the nodes: lists of nodes all of whose neighbours satisfy the triangle inequality"""
    R = set(box(d, t))
    for p in (0, 1):
        S = [l for l in R if sum(l) % 2 == p and min(k(l, f) for f in range(3)) >= 0]
        if S and all(min(k(m, f) for f in range(3)) >= 0 for l in S for m, _ in around(l, R)): yield R, S

# 1. the identity: coefficients of F(a)F(b), with the elements x_i(l) as independent symbols off the diagonal
def quadratic(R, S, d, t, weight):
    out = {}; inside = set(S)
    for y in {m for l in S for m, _ in around(l, R)}:
        w = weight(y); near = [(m, s) for m, s in around(y, R) if m in inside]
        for (a, s), (b, r) in itertools.product(near, near):
            key, c = ((a, a, None), w*sq(d[s[0]], t[s[0]], s[1])) if a == b else ((a, b, tuple(sorted((s, r)))), w)
            out[key] = out.get(key, 0)+c
    return out
def holds(R, S, d, t, g, sign):
    A = quadratic(R, S, d, t, lambda y: F(1)); B = quadratic(R, S, d, t, lambda y: g(y)**2-1)
    for key in set(A) | set(B):
        a, b, _ = key; right = B.get(key, 0)/(g(a)*g(b))
        if a == b: right += sum(sign[i]*bend(d[i], t[i], a[i]) for i in range(3))/g(a)
        if A.get(key, 0) != right: return False
    return True
n = wrong = 0
for _ in range(35):
    M = [random.randint(1, 3) for _ in range(3)]; d = [F(random.randint(0, 4)) for _ in range(3)]
    if random.random() < .5: a = random.randrange(3); d = [x+(H if i != a else 0) for i, x in enumerate(d)]
    t = [a+b for a, b in zip(d, M)]
    for R, S in halves(d, t):
        for f in range(4):
            g = (lambda l, f=f: k(l, f)+1) if f < 3 else (lambda l: sum(l)); s = [-1 if i == f else 1 for i in range(3)]
            assert min(map(g, S)) > 0 and min(g(m) for l in S for m, _ in around(l, R)) >= 1 and holds(R, S, d, t, g, s); n += 1
            if f < 3: wrong += not holds(R, S, d, t, g, [1, 1, 1])
for d2 in range(14):
    for m in range(1, 7):
        for s in range(m+1):
            d = F(d2, 2); t = d+m; a = d+s+H; assert a == 1 or bend(d, t, d+s) == a-((t+1)**2-F(1, 4))*(d*d-F(1, 4))/(a*(a*a-1))
print("1 multiplier identity: %d cases exact; control with the wrong sign fails in %d" % (n, wrong)); assert n > 80 and wrong > 60

# 2. spins 3n,n on two axes and 7n,n on the third
def condition(n):
    dg, tg, df, tf = 2*n, 4*n, 6*n, 8*n; B = lambda d, t: ((t+1)**2-F(1, 4))*(d*d-F(1, 4)); r = F(2*tg+1, 2*dg+1); th = 1/(1-1/(dg+H)**2)
    return B(df, tf)/B(dg, tg)-th*((1+r)**3+(1+1/r)**3)
c = [condition(n) for n in range(1, 101)]; assert min(c) > 0
low = []
for n in range(1, 4):
    d = (F(2*n), F(2*n), F(6*n)); t = (4*n, 4*n, 8*n); R, S = next((R, S) for R, S in halves(d, t) if sum(S[0]) % 2)
    low.append(min((bend(d[0], t[0], l[0])+bend(d[1], t[1], l[1])-bend(d[2], t[2], l[2]))/(k(l, 2)+1) for l in S))
print("2 example: condition (exact) for n = 1,...,100, smallest margin %.3f at n = %d; smallest q for n = 1, 2, 3: %s" % (min(c), c.index(min(c))+1, ", ".join("%.3f" % v for v in low))); assert min(low) > F(3, 4)

# 3. smallest eigenvalue
def gam(x): return math.exp(math.lgamma(x+1)-math.lgamma(x+.5))
def rat(m):                                    # gamma(m/2) = rat(m) pi^(1/2) for odd m and rat(m) pi^(-1/2) for even m
    r = F(1)
    for i in range(1, m+1): r = F(i, 2)/r
    return r
def below(d, t, c):
    """number of eigenvalues of (1/4) D Z^T D^2 Z D on the half with odd sigma that are below c^2: exact, by the signs of the pivots; all t integers"""
    O = [l for l in box(d, t) if min(k(l, f) for f in range(3)) >= 0]; S = {l: i for i, l in enumerate(l for l in O if sum(l) % 2)}; Os = set(O)
    D2 = lambda l: 4*rat(sum(l)+1)*rat(k(l, 0))*rat(k(l, 1))*rat(k(l, 2))
    G = lambda l: math.prod((sq(d[i], t[i], F(m)) for i in range(3) for m in range(d[i]+1, l[i]+1)), start=F(1)); A = [{} for _ in S]
    for y in O:
        if sum(y) % 2 == 0:
            w = G(y)*D2(y)/4; row = [(S[m], sq(d[i], t[i], F(e)) if m[i] > y[i] else F(1)) for m, (i, e) in around(y, Os)]
            for a, p in row:
                for b, q in row: A[a][b] = A[a].get(b, 0)+w*p*q
    for l, a in S.items(): A[a][a] = A[a].get(a, 0)-c*c*G(l)/D2(l)
    neg = 0
    for a in range(len(A)):
        p = A[a][a]; assert p != 0; neg += p < 0; row = {b: v for b, v in A[a].items() if b > a}
        for b, v in row.items():
            for e, u in row.items(): A[b][e] = A[b].get(e, 0)-v*u/p
    return neg
def least(d, t):
    """nodes of the closed half (odd sigma), smallest singular value of Z on it as a map, smallest |lambda|"""
    O = [l for l in box(d, t) if min(k(l, f) for f in range(3)) >= 0]; S = {}; T = {}
    for l in O: h = S if round(sum(l)) % 2 else T; h[l] = len(h)
    if not S: return None
    Z = np.zeros((len(T), len(S))); Os = set(O); D = lambda l: math.sqrt(4*gam((sum(l)+1)/2)*math.prod(gam(k(l, f)/2) for f in range(3)))
    for y, j in T.items():
        for m, (i, e) in around(y, Os): Z[j, S[m]] = math.sqrt(sq(d[i], t[i], e))
    sv = lambda A: np.concatenate([np.linalg.svd(A, compute_uv=False), np.zeros(max(0, A.shape[1]-A.shape[0]))])
    a = sv(Z); b = sv(Z*np.array([[D(m)/2*D(y) for m in S] for y in T])); r = int((a > 1e-9*max(1, a[0])).sum())
    return list(S), a[-1], b[:r].min() if r else 0, len(S)-r
val = []
for n in range(1, 6): S, s, lam, zero = least((2*n, 2*n, 6*n), (4*n, 4*n, 8*n)); val.append(lam); assert zero == 0 and lam >= max(1.22, 1.9*n) and s >= math.sqrt(.75)
for n in (1, 2):
    d, t = (2*n, 2*n, 6*n), (4*n, 4*n, 8*n); lo = F(int(val[n-1]*1000)-1, 1000)
    assert below(d, t, F(19*n, 10)) == 0 and below(d, t, lo) == 0 and below(d, t, lo+F(3, 1000)) >= 1
print("3 smallest |lambda| for n = 1,...,5: %s; for n = 1, 2 confirmed by exact pivots" % ", ".join("%.2f" % v for v in val)); assert " ".join("%.1f" % v for v in val) == "26.5 84.8 172.0 286.2 425.9"

# 4. random spins, all t integers: the best of 35 convex combinations
W = np.array([w for w in itertools.product(range(5), repeat=4) if sum(w) == 4])/4; n = cover = cor = zeros = 0; sharp = 9
while n < 400:
    d = tuple(random.randint(0, 9) for _ in range(3)); t = tuple(a+random.randint(1, 4) for a in d); x = least(d, t)
    if x is None: continue
    S, s, lam, zero = x; n += 1; e = np.array([[bend(d[i], t[i], l[i]) for i in range(3)] for l in S], float); L = np.array(S, float); kk = L.sum(1)[:, None]-2*L
    q = np.stack([(e.sum(1)-2*e[:, f])/(kk[:, f]+1) for f in range(3)]+[e.sum(1)/L.sum(1)], 1); eps = (q@W.T).min(0).max(); zeros += zero > 0; top = max(d)
    if eps > 1e-9: cover += 1; sharp = min(sharp, s/math.sqrt(eps)); assert zero == 0 and s >= math.sqrt(eps)*(1-1e-9) and lam >= math.sqrt(eps)*max(math.sqrt(2), .367*top)*(1-1e-9)
    b = L+.5-e
    if any((2*b[:, f] >= b.sum(1)).all() for f in range(3)): cor += 1; assert lam >= max(1.22, .317*top)
print("4 random spins: %d, the condition holds for %d, smallest ratio %.4f; condition of the corollary on S: %d; with zero modes on S: %d, none of them covered" % (n, cover, sharp, cor, zeros)); assert cover > 100 and cor > 70 and zeros > 30
print("ALL CHECKS PASSED")
