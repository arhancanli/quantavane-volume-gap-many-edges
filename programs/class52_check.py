"""Checks of Theorem 4 (class 5.2 for every common spin), parts (ii) and (iii): Sections 6.3 to 6.7 of the paper.
Self-contained, standard library and numpy.  Spins are passed doubled (integers).  Fractions where the text says exact, otherwise double precision.
1 the operator from spin matrices against Lemma 17      2 the factorisation, Lemma 18      3 the spectrum of X, Lemma 19
4 part (ii) on a grid      5 the reduction to a triangular matrix      6 the explicit inverse and its bound      7 part (iii)      8 numerical values"""
import itertools, math, random
from fractions import Fraction as Fr
import numpy as np
PI = math.pi; random.seed(1)

def spin(tj):
    n = tj+1; j = tj/2; m = np.array([j-i for i in range(n)]); Jp = np.zeros((n, n), complex)
    for i in range(n-1): Jp[i, i+1] = math.sqrt(j*(j+1)-m[i+1]*(m[i+1]+1))
    return [(Jp+Jp.conj().T)/2, (Jp-Jp.conj().T)/2j, np.diag(m).astype(complex)]
def operator_spectrum(tJ, tj):
    """|eigenvalues| of C on the states of the four spins j2..j5 with total spin J (highest weight vectors)"""
    dims = [t+1 for t in tj]; D = int(np.prod(dims)); S = []
    for a in range(4):
        L = int(np.prod(dims[:a])); R = int(np.prod(dims[a+1:]))
        S.append([np.kron(np.kron(np.eye(L), c), np.eye(R)) for c in spin(tj[a])])
    tot = [sum(S[a][c] for a in range(4)) for c in range(3)]
    idx = np.where(np.abs(np.diag(tot[2]).real-tJ/2) < 1e-9)[0]; up = tot[0]+1j*tot[1]
    u, s, vh = np.linalg.svd(up[:, idx]); r = int((s > 1e-9).sum()); H = np.zeros((D, len(idx)-r), complex); H[idx] = vh[r:].conj().T
    if H.shape[1] == 0: return np.array([])
    C = np.zeros((D, H.shape[1]), complex)
    for a, b, c in itertools.combinations(range(4), 3):
        for x, y, z in ((0, 1, 2), (1, 2, 0), (2, 0, 1)): C += S[a][x]@(S[b][y]@(S[c][z]@H))-S[a][x]@(S[b][z]@(S[c][y]@H))
    return np.sort(np.abs(np.linalg.eigvalsh(H.conj().T@C)))
def G(t, tp, tq):                              # G1 or G2, exact
    a = Fr(tp+tq, 2)+1; b = Fr(abs(tp-tq), 2); t = Fr(t, 2); return (a*a-t*t)*(t*t-b*b)
def grid(tJ, tj):                              # R and Omega, pairs (2l, 2kappa)
    j2, j3, j4, j5 = tj
    R = [(l, k) for l in range(abs(j2-j3), j2+j3+1, 2) for k in range(abs(j4-j5), j4+j5+1, 2)]
    return R, [r for r in R if abs(r[0]-r[1]) <= tJ <= r[0]+r[1]]
def hops(tJ, tj):
    """neighbours in Omega with the element of C (Lemma 17) and the element of Z"""
    R, O = grid(tJ, tj); O = set(O); J = tJ/2; out = []
    for l, k in O:
        s = (l+k)/2; d = (l-k)/2
        if (l-2, k) in O:
            z = float(G(l, tj[0], tj[1]))/(l*l-1); out.append(((l-2, k), (l, k), math.sqrt(z*(s-J)*(s+J+1)*(J+d)*(J+1-d))/4, math.sqrt(z)))
        if (l, k-2) in O:
            z = float(G(k, tj[2], tj[3]))/(k*k-1); out.append(((l, k-2), (l, k), math.sqrt(z*(s-J)*(s+J+1)*(J-d)*(J+1+d))/4, math.sqrt(z)))
    return sorted(O), out
def half(tJ, r): return ((r[0]+r[1]-tJ)//2) % 2
def blocks(tJ, tj):
    O, h = hops(tJ, tj); S = [r for r in O if half(tJ, r) == 0]; T = [r for r in O if half(tJ, r) == 1]
    iS = {r: i for i, r in enumerate(S)}; iT = {r: i for i, r in enumerate(T)}; C = np.zeros((len(T), len(S))); Z = np.zeros((len(T), len(S)))
    for p, q, c, z in h:
        if half(tJ, p): p, q = q, p
        C[iT[q], iS[p]] = c; Z[iT[q], iS[p]] = z
    return S, T, C, Z
def least(M):                                  # smallest non-zero singular value
    if min(M.shape) == 0: return None
    s = np.linalg.svd(M, compute_uv=False); s = s[s > 1e-9*max(1, s.max())]; return s.min() if len(s) else None

# 1. Lemma 17
n = 0; err = 0
while n < 60:
    tj = tuple(random.randint(1, 4) for _ in range(4)); tJ = random.randint(1, 8)
    if (tJ+sum(tj)) % 2 or np.prod([t+1 for t in tj]) > 260: continue
    S, T, C, Z = blocks(tJ, tj)
    if len(S)+len(T) == 0: continue
    e = operator_spectrum(tJ, tj); s = np.linalg.svd(C, compute_uv=False) if min(C.shape) else np.array([])
    f = np.sort(np.concatenate([s, s, np.zeros(len(S)+len(T)-2*len(s))])); assert len(e) == len(f); err = max(err, np.abs(e-f).max()); n += 1
print("1 operator from spin matrices against the matrix elements: %d spin sets, largest difference %.0e" % (n, err)); assert err < 1e-9
# 2. Lemma 18: C = D Z D/4 and D^2 >= (4/pi)(J+1/2)
def gam(x): return math.exp(math.lgamma(x+1)-math.lgamma(x+.5))
err = 0; low = 9; n = 0
for _ in range(600):
    tj = tuple(random.randint(1, 12) for _ in range(4)); tJ = random.randint(1, 20)
    if (tJ+sum(tj)) % 2: continue
    O, h = hops(tJ, tj)
    D2 = {r: 4*gam((r[0]+r[1]-tJ)/4)*gam((r[0]+r[1]+tJ+2)/4)*gam((tJ+r[0]-r[1])/4)*gam((tJ-r[0]+r[1])/4) for r in O}
    for r in O: low = min(low, D2[r]/(4/PI*(tJ+1)/2))
    for p, q, c, z in h: err = max(err, abs(math.sqrt(D2[p]*D2[q])*z/4-c)/c); n += 1
for tJ in list(range(1, 200))+[1001]:          # s = J, ..., J+60 and all d
    f = min(2*gam(i/2)*gam((tJ+i+1)/2) for i in range(61)); h = min(2*gam(i/2)*gam((tJ-i)/2) for i in range(tJ+1)); low = min(low, f*h/(4/PI*(tJ+1)/2))
print("2 factorisation: %d elements, relative difference %.0e; smallest D^2/((4/pi)(J+1/2)) = %.9f (proved: at least 1)" % (n, err, low)); assert err < 1e-9 and low > 1-1e-9
# 3. Lemma 19
err = 0
for p in range(1, 15):
    for q in range(1, 15):
        o = [math.sqrt(float(G(l, p, q))/(l*l-1)) for l in range(abs(p-q)+2, p+q+1, 2)]; mn = min(p, q)
        err = max(err, np.abs(np.linalg.eigvalsh(np.diag(o, 1)+np.diag(o, -1))-np.arange(-mn, mn+1, 2)).max())
print("3 spectrum of X: %d pairs of spins, largest difference from 2m %.0e" % (14*14, err)); assert err < 1e-9
# 4. part (ii), all three cases, the pairs (j2,j3),(j4,j5) and (j3,j4),(j5,j2)
def cases(tJ, t):
    j2, j3, j4, j5 = t; x = abs(j2-j3); y = abs(j4-j5)
    return (tJ % 2 == 0 and j2 % 2 == j3 % 2 and j4 % 2 == j5 % 2 and j2 % 2 != j4 % 2,
            tJ % 2 == 0 and (j2+j3) % 2 == 1 and (min(j2, j3)-min(j4, j5)) % 2 == 1 and x+y >= tJ, max(j2+j3-y, j4+j5-x) <= tJ <= x+y)
cnt = [0, 0, 0]; tot = n = 0; ms = mq = 9
for tJ in range(1, 13):
    for tj in itertools.product(range(1, 8), repeat=4):
        if (tJ+sum(tj)) % 2 or len(grid(tJ, tj)[1]) < 2: continue
        tot += 1; hit = False
        for t in (tj, tj[1:]+tj[:1]):
            c = cases(tJ, t)
            if not any(c): continue
            S, T, C, Z = blocks(tJ, t); s = least(Z)
            if s is None: continue
            hit = True; ms = min(ms, s); mq = min(mq, 2*least(C)*PI/(tJ+1)); cnt = [u+v for u, v in zip(cnt, c)]
        n += hit
print("4 part (ii): %d of %d spin sets, 2J <= 12, 2j <= 7 (with both pairings: a %d, b %d, c %d); smallest sigma(Z) %.6f (proved 1); smallest |lambda(Q)| pi/(2J+1) = %.3f (proved 1)" % (n, tot, *cnt, ms, mq)); assert ms > 1-1e-9 and mq > 1
# 5. the reduction for j2 = 1/2, followed step by step; all numbers doubled
n = 0; kinds = [0, 0, 0, 0]; big = 0
for tJ, p, j4, j5 in itertools.product(range(1, 15), range(0, 15), range(1, 11), range(1, 11)):
    if (tJ+1+p+1+j4+j5) % 2: continue
    tj = (1, p+1, j4, j5); O = set(grid(tJ, tj)[1]); K = list(range(abs(j4-j5), j4+j5+1, 2)); n += 1
    lo = sorted((abs(p-tJ), abs(p+2-tJ))); assert lo[1]-lo[0] == (0 if p-tJ == -1 else 2) and lo[1] <= p+tJ
    I = [k for k in K if lo[1] <= k <= p+tJ]; low = lo[0] != lo[1] and lo[0] in K; upp = p+tJ+2 in K
    assert O == {(l, k) for l in (p, p+2) for k in I} | ({(p if abs(p-tJ) < abs(p+2-tJ) else p+2, lo[0])} if low else set()) | ({(p+2, p+tJ+2)} if upp else set())
    if not I: assert len(O) <= 1; kinds[3] += 1; continue
    c, e = I[0], I[-1]; assert c == (lo[0]+2 if low else K[0]) and e == (p+tJ if upp else K[-1])
    S, T, C, Z = blocks(tJ, tj)
    extra = lo[0] if low else p+tJ+2 if upp else None
    if extra is not None and extra in [k for _, k in S] and not (extra in I): S, T, C, Z = T, S, C.T, Z.T
    S = [k for _, k in S]; T = [k for _, k in T]; assert len(set(S)) == len(S) and len(set(T)) == len(T) and set(I) <= set(S) & set(T)
    if extra is None:
        kinds[0] += 1; assert S and sorted(S) == K == sorted(T) and (least(Z) is None or least(Z) > 1-1e-9); continue
    kinds[1 if low else 2] += 1; S1 = sorted(S); rows = [k-2 for k in S1] if low else [k+2 for k in S1]; assert set(rows) <= set(T)
    assert S1 == list(range(c, S1[-1]+1, 2)) and (S1[-1] in (e, e+2) if low else S1[-1] == e)
    A = Z[np.ix_([T.index(k) for k in rows], [S.index(k) for k in S1])]; assert np.allclose(A, np.tril(A) if low else np.triu(A)) and np.diag(A).min() > 0
    nrm = 1/np.linalg.svd(A, compute_uv=False).min(); big = max(big, nrm); assert np.linalg.svd(Z, compute_uv=False)[:len(S)].min() > 1/nrm-1e-9
print("5 reduction: %d spin sets (no extra node %d, lower one %d, only the upper one %d, I empty %d); largest norm of the inverse %.3f (proved: below 15.7)" % (n, *kinds, big)); assert big < 15.7
# 6. the two solutions, the inverse, the bound
def y2(k, b1, b): return (b*b-k*k)*(k*k-b1*b1)/(4*k*k-1)
nid = 0
for tb1 in range(0, 9):
    for m in range(3, 13):
        b1 = Fr(tb1, 2); b = b1+m; al = lambda k: ((k+1)**2-b1*b1)/(2*k+1); be = lambda k: ((k+1)**2-b*b)/(2*k+1)
        for i in range(1, m-1): k = b1+i; assert be(k) == 1-y2(k, b1, b)/al(k-1) and al(k) == 1-y2(k, b1, b)/be(k-1); nid += 2
err = 0; big = 0; rat = 0; sm = 0; C1 = 8**.25*math.sqrt(PI/2); assert C1 < 2.108 and 2.108*(math.sqrt(3)*PI+2) < 15.7 and 2/(15.7*PI) > .0405
for tb1 in list(range(0, 13))+[40, 1000]:
    for m in (2, 3, 4, 5, 8, 13, 30, 60):
        b1 = tb1/2; b = b1+m; ka = b1+np.arange(m); y = np.concatenate([[0], np.sqrt(y2(ka[1:], b1, b))]); D = b*b-b1*b1; U = [1.]; V = [1.]
        for i in range(m-1):
            k = ka[i]; al = ((k+1)**2-b1*b1)/(2*k+1); be = ((k+1)**2-b*b)/(2*k+1); r, r1 = (al, be) if i % 2 == 0 else (be, al)
            U.append(-r/y[i+1]*U[-1]); V.append(-r1/y[i+1]*V[-1])
        U = np.array(U); V = np.array(V); w = y[1]*(U[1]*V[0]-U[0]*V[1]); g = np.tril((np.outer(U, V)-np.outer(V, U))/w, -1)
        q = np.concatenate([[1], (ka[1:]**2-b1*b1)/(b*b-ka[1:]**2)]); om = (2*ka+1)/D*(q**.25+q**-.25)**2
        for i in range(m-1):
            rho = np.cumprod([q[t]**((-1)**(t-i-1)) for t in range(i+1, m)]); bd = np.sqrt((2*ka[i+1:]+1)*(2*ka[i]+1))/D*(rho**.5+rho**-.5)
            rat = max(rat, (np.abs(g[i+1:, i])/bd).max()); assert (bd <= C1*np.sqrt(om[i+1:]*om[i+1])*(1+1e-9)).all()
        sm = max(sm, 2.108*om[1:].sum()); Z = np.eye(m)+np.diag(y[1:], 1)+np.diag(y[1:], -1)
        for c, e in {(c, e) for c in (1, 2, m//2, m-1) for e in (c, c+1, m//2, m-1) if 1 <= c <= e <= m-1}:
            for A, h in ((Z[c-1:e, c:e+1], g[c:e+1, c-1:e]), (Z[c:e+1, c-1:e], g[c:e+1, c-1:e].T)):
                err = max(err, np.abs(A@h-np.eye(e-c+1)).max()); big = max(big, np.linalg.norm(h, 2))
print("6 identities (14) exact: %d; explicit inverse, largest error %.0e; elements at most %.3f of the bound (16); norm %.3f, 2.108 times the sum of omega_t %.2f (proved: below 15.7)" % (nid, err, rat, big, sm)); assert err < 1e-9 and rat < 1+1e-9 and big < 15.7 and sm < 15.7
# 7. part (iii)
n = 0; ms = mq = 9; arg = None
def part3(tJ, tj):
    global n, ms, mq, arg
    S, T, C, Z = blocks(tJ, tj); s = least(Z)
    if s is None: return
    n += 1; ms = min(ms, s); c = 2*least(C)/(tJ/2+.5)
    if c < mq: mq = c; arg = (tJ, tj)
for tJ, j3, j4 in itertools.product(range(1, 17), range(1, 14), range(1, 12)):
    for j5 in range(j4, 14):
        if (tJ+1+j3+j4+j5) % 2 == 0: part3(tJ, (1, j3, j4, j5))
for _ in range(1500):
    tJ = random.randint(1, 120); j3 = random.randint(1, 150); j4 = random.randint(1, 150); j5 = max(1, min(j3+j4+tJ-1, random.randint(1, 300)))
    if (tJ+1+j3+j4+j5) % 2 == 0: part3(tJ, (1, j3, j4, j5))
print("7 part (iii): %d spin sets with a spin 1/2; smallest sigma(Z) %.4f (proved 1/15.7); smallest |lambda(Q)|/(J+1/2) = %.4f at 2J = %d, 2j = %s (proved 0.0405)" % (n, ms, mq, *arg)); assert ms > 1/15.7 and mq > .0405
# 8. the numerical values printed in the paper; they are not part of a proof
row = []
for tJ in range(1, 11):
    best = (9e9, None)
    for tj in itertools.product(range(1, 10), repeat=4):
        if (tJ+sum(tj)) % 2 or tj != min([u[i:]+u[:i] for u in (tj, tj[::-1]) for i in range(4)]): continue
        c = least(blocks(tJ, tj)[2])
        if c is not None and 2*c < best[0]-1e-12: best = (2*c, tj)
    row.append(best); assert (1 in best[1]) == (tJ != 5)
print("8 numerical: smallest |lambda(Q)| over all 2j <= 9 for 2J = 1,...,10:", ", ".join("%.3f" % r[0] for r in row)); assert ["%.3f" % r[0] for r in row] == "1.139 1.838 1.869 2.635 3.203 3.970 4.610 5.243 5.871 6.497".split()
s = least(blocks(21, (60, 61, 61, 61))[3]); print("  sigma(Z) at J = 21/2 and spins 30, 61/2, 61/2, 61/2: %.3f" % s); assert "%.3f" % s == "0.655"
print("ALL CHECKS PASSED")
