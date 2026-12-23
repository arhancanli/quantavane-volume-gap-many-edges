"""Exact computation for Theorem 7 (vi) of the paper (cubic vertex, smaller spin at most 3/2 on every axis).  Needs numpy and python-flint.
For one protruding axis f with the other axes g, h let x = d_g, y = d_h, N = N_f, d_f = x+y+N+1-2mu_f, and let R(x,y) = det(1 - Z) on the nodes with k_f >= 0.
R times the product of the factors 2d_i+2r+1 that can occur in its denominators is a polynomial P whose degrees in x and y are bounded beforehand (Section 8.7),
so its values on a grid of that size determine it.  The program expands P at every point (x0,y0) of the paper and tests that all coefficients have one sign.
Then 1 is no singular value of the block for x > x0, y > y0.     An argument 2 takes only the spins up to 1 (a short test); without argument: up to 3/2, the statement of the paper."""
import itertools, math, random, sys
import numpy as np
from flint import fmpq, fmpq_mat, fmpz_mat
TOP = int(sys.argv[1]) if len(sys.argv) > 1 else 3
random.seed(3)

def square(M, s, d):
    """x(l)^2 between the levels s-1 and s, l = d+s, for a pair of spins with 2mu = M and difference d (rational)"""
    a = s*(M-s+1); num = (2*d+s)*(2*d+M+1+s)
    if s == 1: num /= 2*d+1                                  # this factor cancels
    else: num /= 2*d+2*s-1
    return a*num/(2*d+2*s+1) if s < M else a*(2*d+s)/(1 if s == 1 else 2*d+2*s-1)/(1 if s > 1 else 2*d+1)

class Family:
    """axes in the order g, f, h; a node is given by the levels (l_g-d_g, t_f-l_f, l_h-d_h), and k_f = sum of the levels - N - 1"""
    def __init__(self, M, N):
        self.M, self.N = M, N
        O = [v for v in itertools.product(*[range(m+1) for m in M]) if sum(v) >= N+1]; A = [v for v in O if (sum(v)-N) % 2 == 0]; B = [v for v in O if (sum(v)-N) % 2]
        self.closed = len(A) > 0                              # A: k_f odd (the closed half), B: k_f even
        if len(B) < len(A): A, B = B, A                       # the determinant can be taken on the smaller half
        ia = {v: i for i, v in enumerate(A)}; self.shape = len(A), len(B); self.hops = []
        for j, v in enumerate(B):
            for i in range(3):
                for e in (1, -1):
                    w = v[:i]+(v[i]+e,)+v[i+1:]
                    if w in ia: self.hops.append((ia[w], j, i, max(v[i], w[i]), e))        # e = 1: A has the higher level
        lines = lambda i, r: sum(1 for v in itertools.product(*[range(m+1) if q != i else (r if i != 1 else M[1]-r,) for q, m in enumerate(M)]) if sum(v) >= N+1)
        self.power = [[lines(i, r) for r in range(1, M[i])] for i in range(3)]             # exponents of 2d_i+2r+1
        self.deg = sum(self.power[0])+sum(self.power[1]), sum(self.power[2])+sum(self.power[1])
    def d(self, x, y): return x, x+y+self.N+1-self.M[1], y
    def det(self, x, y, value=1):
        """det(value^2 - Z Z^T) on the smaller half; the element of Z is 1 for a step up and x(l)^2 for a step down"""
        d = self.d(x, y); X = [[None]+[square(m, s, d[i]) for s in range(1, m+1)] for i, m in enumerate(self.M)]; X[1][1:] = X[1][:0:-1]
        n, k = self.shape; U = [[0]*k for _ in range(n)]; V = [[0]*n for _ in range(k)]
        for a, b, i, s, e in self.hops:
            U[a][b], V[b][a] = (X[i][s], 1) if e > 0 else (1, X[i][s])
        W = fmpq_mat(n, k, [fmpq(z) for r in U for z in r])*fmpq_mat(k, n, [fmpq(z) for r in V for z in r]); one = fmpq_mat(n, n, [fmpq(value*value*(i == j)) for i in range(n) for j in range(n)])
        return (one-W).det()
    def factor(self, x, y):
        r = fmpq(1)
        for d, p in zip(self.d(x, y), self.power):
            for q, e in enumerate(p, 1): r *= (2*d+2*q+1)**e
        return r
    def polynomial(self, value=1):
        """matrix of the coefficients of x^a y^b, from the values at x = 1,...,deg_x+1, y = 1,...,deg_y+1"""
        nx, ny = self.deg[0]+1, self.deg[1]+1; f = fmpq
        val = fmpq_mat(nx, ny, [self.det(f(x), f(y), value)*self.factor(f(x), f(y)) for x in range(1, nx+1) for y in range(1, ny+1)])
        inv = lambda n: fmpq_mat(fmpz_mat(n, n, [x**a for x in range(1, n+1) for a in range(n)])).inv()
        return inv(nx)*val*inv(ny).transpose()

def shifted(C, x0, y0):
    n, m = C.nrows(), C.ncols(); T = lambda k, z: fmpq_mat(k, k, [math.comb(b, a)*z**(b-a) if b >= a else fmpq(0) for a in range(k) for b in range(k)])
    return T(n, x0)*C*T(m, y0).transpose()
def one_sign(F, C):
    s = max(0, F.M[1]-F.N-1); pts = [(fmpq(h, 2), s-fmpq(h, 2)) for h in range(2*s+1)]
    return len(pts), all(len({c > 0 for c in shifted(C, *p).entries() if c != 0}) == 1 for p in pts)
def numeric(M, N, dg, dh):
    """independent: eigenvalues of Z on the nodes with k_f >= 0, from x(l)^2 = ((t+1)^2-l^2)(l^2-d^2)/(4l^2-1) in floating point"""
    d = (dg, dg+dh+N+1-M[1], dh); L = [np.arange(m+1)+e for m, e in zip(M, d)]; X = []
    for l, e in zip(L, d):
        b = l[1:]; t = l[-1]; o = np.sqrt(((t+1)**2-b*b)*(b*b-e*e)/(4*b*b-1)); X.append(np.diag(o, 1)+np.diag(o, -1))
    I = [np.eye(m+1) for m in M]; Z = np.kron(np.kron(X[0], I[1]), I[2])+np.kron(np.kron(I[0], X[1]), I[2])+np.kron(np.kron(I[0], I[1]), X[2])
    l = np.array(list(itertools.product(*L))); keep = l[:, 0]+l[:, 2]-l[:, 1] > -.5
    return np.linalg.eigvalsh(Z[np.ix_(keep, keep)])

if __name__ == "__main__":
    fam = [(M, N) for M in itertools.product(range(1, TOP+1), repeat=3) if sum(M) % 2 == 0 and M[0] <= M[2] for N in range(sum(M)-1)]
    cones = bad = 0; err = 0; low = 9; size = (0, 0); points = 0
    for M, N in fam:
        F = Family(M, N); assert F.closed
        C = F.polynomial(); n, good = one_sign(F, C); cones += n; bad += not good; size = max(size, F.deg); points += (F.deg[0]+1)*(F.deg[1]+1)
        for _ in range(2):                                    # the polynomial against the eigenvalues in floating point, at spins with d_g, d_h half-integers
            a, b = random.randint(0, 9), random.randint(0, 9)
            if (a+b)/2+N+1-M[1] < 0: a, b = 2*M[1], 1
            x, y = fmpq(a, 2), fmpq(b, 2); val = sum((C[i, j]*x**i*y**j for i in range(C.nrows()) for j in range(C.ncols())), fmpq(0))/F.factor(x, y)
            ev = numeric(M, N, a/2, b/2); err = max(err, abs(np.prod(1-ev)/float(val)-1)); low = min(low, min(abs(ev[abs(ev) > 1e-6])))
    print("families %d, values computed %d, largest degrees (%d, %d), cones %d, not of one sign %d" % (len(fam), points, size[0], size[1], cones, bad), flush=True)
    print("against eigenvalues in floating point: largest relative difference %.0e; smallest non-zero |eigenvalue| there %.4f" % (err, low))
    mixed = 0; small = [(M, N) for M, N in fam if sum(M) <= 4]
    for M, N in small: F = Family(M, N); mixed += not one_sign(F, F.polynomial(3))[1]
    print("control, the value 3 in place of 1: not of one sign in %d of %d small families" % (mixed, len(small)))
    assert len(fam) == {2: 11, 3: 40}[TOP] and bad == 0 and err < 1e-6 and low >= 1 and mixed > 0
    print("ALL CHECKS PASSED" if TOP == 3 else "short test passed")
