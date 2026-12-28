"""Eisenstein transport, symmetric Pade rows and isogeny tests. Run with Python 3.10+."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, lcm, prod, isqrt


def cutoff_table():
    # ln is correctly rounded in Decimal. Convert adjacent decimals to exact
    # rationals, then integrate the box costs independently of the closed formula.
    def log(x, side):
        with localcontext() as ctx:
            ctx.prec = 55
            y = Decimal(x).ln()
            return F(y.next_plus() if side else y.next_minus()) if x != 1 else F(0)

    def threshold(name, r, rho, norm, g, half, kappa, delta, expected, old=False):
        d = len(monomials(r))
        span = d - delta
        density = F(1, 2) if half else F(1)
        indices = density * delta
        slack = (span - indices) - (d-1 + (g-1)*indices)
        assert slack == F(1, 2)
        ends = []
        for side in (False, True):
            h = sum(F(1, i) for i in range(1, 2*r+1))
            L, two = log(norm, side)/2, log(2, side)
            cost = h * (2*two if old else 1)
            # Integral over 0<=x<=span of x(h+L) + rho log(2) (x-1)_+.
            image = ((cost+L)*span**2 + rho*two*(span-1)**2)/2
            weights = d*rho*two/2
            small = density*(image+weights)/(density*delta)
            total = (d-1)*(small+two) + indices*((kappa+9*r)*two+4*L+cost)
            ends.append(total/slack)
        lo, hi = ends
        assert expected-1 < lo < hi < expected and hi-lo < F(1, 10**45)
        lower, upper = cutoff(r, rho, norm, kappa=kappa, g=g, theta=density,
                              delta=delta, old=old)
        assert expected-1 < lower <= lo < hi <= upper < expected
        if name == "Gaussian PNT":
            assert 12115*log(3, True) < lo < hi < 12116*log(3, False) < 13311
            assert 4520*log(19, True) < lo < hi < 4521*log(19, False)
        print(f"B {name:18} {float(lo):18.10f}  ceiling {expected}")

    for name, r, rho, norm, basic, sym, old in (
        ("Gaussian", 1, F(5, 2), 1, 13311, 7858, 15842),
        ("eight", 2, F(5, 2), 163, 2394424, 1431030, 2699628),
        ("Eisenstein", 1, F(2), 1, 11962, 7062, None)):
        if old:
            threshold(name+" old", r, rho, norm, 4, False, 4, F(1, 10), old, True)
        threshold(name+" PNT", r, rho, norm, 4, False, 4, F(1, 10), basic)
        threshold(name+" sym", r, rho, norm, 4, True, 2, F(1, 6), sym)
    threshold("Eisenstein cubic", 1, F(2), 1, 3, False, 2, F(1, 8), 9512)
    for p, k, limit in [(3, 12117, 13311), (19, 4521, 13311),
                        (3, 7153, 7858), (19, 2669, 7858),
                        (3, 14421, 15842), (19, 5381, 15842)]:
        assert (k-1)*log(p, True) < limit < k*log(p, False)


def rational_model():
    # P=Y_c^2, q=-P_u. Verify X^j q/2=(a+bX+2U')P-U P_X,
    # i.e. find the exact differential d(U/Y_c) in the rational model.
    # After clearing d the degrees in u and X are <=3 and <=4.
    for u in map(F, range(-3, 4)):
        d = -1-3*u-3*u*u
        for j, (a, b) in enumerate(((1+3*u, -3), (-F(2, 3)-u, -1-3*u))):
            a, b = a/(2*d), b/(2*d)
            v2, v1 = -b, a+u*b-F(j,2)
            v0 = (-a*u-b*u/3-u*v2-j*F(1, 6)-(1-j)*F(1, 2))/3
            for x in map(F, range(-3, 4)):
                q = x*x+x/3+F(1, 9)
                P = x**3-F(1, 27)-u*q
                Px = 3*x*x-u*(2*x+F(1, 3))
                U = v0 + v1*x + v2*x*x
                assert (a+b*x+2*v1+4*v2*x)*P-U*Px == x**j*q/2
        # j via b2,b4,b6,b8 on a general Weierstrass equation
        b2, b4, b6 = -4*u, -2*u/3, -4*(1+3*u)/27
        b8 = (b2*b6-b4*b4)/4
        disc = -b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6
        assert disc == -16*d*d/27 and b2*b2-24*b4 == 16*u*(u+1)
    print("A direct rational de Rham certificates, c4 and discriminant")


def v(n, p):
    assert n
    return next(i for i in range(abs(n).bit_length()+1) if n % p**(i+1))


def taylor():
    # Scalar equation in u only. Recover row two from the Wronskian system.
    first = [[F(1), F(-1, 2)], [F(0), F(3, 2)]]
    for f in first:
        for n in range(1, 121):
            f.append(-3*(4*n*n*f[n]+(2*n-1)**2*f[n-1])/(4*n*(n+1)))
    cols = []
    for f in first:
        h = [((1+6*n)*f[n]+2*(n+1)*f[n+1]+(6*n-3)*(f[n-1] if n else 0))/3
             for n in range(121)]
        for n in range(120):
            assert 2*((n+1)*h[n+1]+3*n*h[n]+(3*(n-1)*h[n-1] if n else 0)) == (
                2*f[n]/3+h[n]+(f[n-1]+3*h[n-1] if n else 0))
        cols.extend((f[:121], h))
    a, c, b, d = cols
    common = 1
    for n in range(121):
        common = lcm(common, n or 1)
        assert sum(a[i]*d[n-i]-b[i]*c[n-i] for i in range(n+1)) == (n == 0)
        for row in cols:
            z = row[n]*9*common*4**n
            assert z.denominator == 1 and z.numerator % (3**((n+1)//2)) == 0
        if n % 2 == 0:
            assert v(a[n].denominator, 2) == 2*n-n.bit_count()
    print("A scalar jets 0..120, determinant, exact even losses and tau scaling")
    return a, b


def variable_denominators():
    # Integer polynomials C_n at the variable Legendre point x.
    # The scaled second row equals C_{n+1} + (2nw+x)C_n + (2n-1)2dn C_{n-1}.
    losses = []
    for col in (0, 1):
        prev, cur = [1-col], [col, col-1]
        common = 1
        for n in range(1, 81):
            common = lcm(common, n)
            nxt = [0]*(n+2)
            second = [0]*(n+2)
            for i, a in enumerate(cur):
                nxt[i] += 2*n*a
                nxt[i+1] -= 4*n*a
                second[i+1] += a
            for i, a in enumerate(prev):
                t = (2*n-1)**2*a
                nxt[i+1] += t
                nxt[i+2] -= t
                second[i+1] -= (2*n-1)*a
                second[i+2] += (2*n-1)*a
            assert all(x*2**n*common % factorial(n) == 0 for x in cur+second)
            gauss = sum(x*(-1)**i for i, x in enumerate(cur))
            e = 3*(n//2)+2*(n % 2)
            if not col:
                losses.append(gauss)
            else:
                assert (gauss | losses[n-1]) % 2**(2*n-e+1) != 0
            assert gauss % 2**(2*n-e) == 0
            assert (common*comb(2*n, n)) % lcm(*range(1, 2*n+1)) == 0
            prev, cur = cur, nxt
    print("B variable-point divided derivatives through order 80, both rows")


def box_checks():
    for r in (1,2):
        d = len(monomials(r))
        fixed = sum(m[:4] == m[4:] for m in monomials(r))
        n = 12
        M = n*d-n//6
        common = [1]
        for j in range(1,M+1):
            common.append(lcm(common[-1],j))
        costs = [prod(common[l//a] for a in range(1,2*r+1)) for l in range(M+1)]
        for orders in product(range(11),repeat=2*r):
            assert costs[sum(orders)] % prod(common[i] for i in orders) == 0
        for twice in (4,5):
            for l in range(0,M,2):
                cleared = costs[l] << (twice*max(l-n,0)//2)
                for j in range(min(l,n)+1):
                    weight = 1 << ((twice*(n-j)+1)//2)
                    den = costs[l-j] << (twice*(l-j)//2)
                    assert cleared*weight % den == 0
            # Compare the quadratic leading coefficients using exact sums.
            sums = []
            for n0 in (12,24,36):
                end = n0*d-n0//6
                counts = [(d+(-1)**j*fixed)//2 for j in range(n0+1)]
                assert sum(counts)-end//2 == n0//12+(d+fixed)//2
                w = sum(c*((twice*(n0-j)+1)//2) for j,c in enumerate(counts))
                sums.append(w+sum(twice*max(l-n0,0)//2 for l in range(0,end,2)))
            assert sums[2]-2*sums[1]+sums[0] == twice*(144*d+(12*d-14)**2)//4
    print("B sorted lcm products, symmetric convolution weights and leading costs")


# Split residue field for Taylor, differential and Pade tests.
P = 2017


def monomials(r):
    # Variables by column [A,C], [B,D], [A',C'], [B',D'].
    return [tuple(y for pair in zip(k, (a-b for a,b in zip(s,k))) for y in pair)
            for s in product(range(r+1), repeat=4)
            if s[0]+s[1] == s[2]+s[3] == s[0]+s[2] == r
            for k in product(*(range(x+1) for x in s))]


def multiply(a, b, length=None):
    size = len(a)+len(b)-1 if length is None else length
    z = [0]*size
    for i, x in enumerate(a[:size]):
        for j, y in enumerate(b[:size-i]):
            z[i+j] += x*y
    return [x % P for x in z]


def system(family, r):
    # D0 and sparse matrix D0*G, derived from the two rank-two connections.
    w = next(i for i in range(P) if (i*i+i+1) % P == 0)
    tau = 1+2*w
    if family in ("common", "sym0"):
        slopes = (w, -w*w) if family == "common" else (1, -1)
        parts = []
        for s in slopes:
            u = s*pow(tau, -1, P) % P
            parts.append(([-1,-3*u,-3*u*u], [[1,3*u],[-3],[-2*pow(3,-1,P),-u],[-1,-3*u]], u))
    else:
        rad = {"symG":1, "eight":163, "real":1}[family]
        s = next(i for i in range(P) if (i*i+rad) % P == 0)
        parts = [([2,-3*u,u*u], [[1,-u],[1],[1,-u],[-1,u]], u)
                 for u in ((1,1) if family == "real" else (s,-s))]
    roots = [{x for x in range(P) if value(d,x) == 0} for d, _, _ in parts]
    assert all(len(t)==2 for t in roots)
    assert len(roots[0] & roots[1]) == {"common":1, "real":2}.get(family,0)
    D = [1,2,2,1] if family == "common" else multiply(parts[0][0], parts[1][0])
    if family == "sym0":
        assert D == [1,0,1,0,1]
    mats = []
    for d, entries, s in parts:
        q = []
        for j in range(len(D)-2):
            q.append((D[j]-sum(d[i]*q[j-i] for i in range(1,min(2,j)+1)))*pow(d[0],-1,P)%P)
        assert multiply(q,d)==D
        mats.append([multiply(q,[x*s*pow(2,-1,P) for x in a]) for a in entries])
    basis = monomials(r)
    edges = []
    for i, m in enumerate(basis):
        for a, k in enumerate(m):
            if k:
                for row in range(2):
                    exp = list(m)
                    exp[a] -= 1
                    exp[a//2*2+row] += 1
                    edges.append((i,basis.index(tuple(exp)),[k*x%P for x in mats[a//4][2*(a%2)+row]]))
    return D, edges, basis


def value(a, t):
    y = 0
    for x in reversed(a):
        y = (y*t+x) % P
    return y


def jets(D, edges, basis, length):
    # Directly evolve the column of restricted monomials at zero.
    f = [[int(sum(m[i] for i in (1,2,5,6))==0)] for m in basis]
    for n in range(length-1):
        rhs = [-sum(D[k]*(n+1-k)*z[n+1-k] for k in range(1,min(n+1,len(D)))) for z in f]
        for i,j,poly in edges:
            rhs[i] += sum(x*f[j][n-k] for k,x in enumerate(poly) if k<=n)
        scale = pow(D[0]*(n+1), -1, P)
        for z,x in zip(f,rhs):
            z.append(x*scale%P)
    return f


def pivots(rows):
    echelon = {}
    used = []
    for j, vec in enumerate(rows):
        v = list(vec)
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in echelon:
                u = pow(v[i], -1, P)
                echelon[i] = [x*u%P for x in v]
                used.append(j)
                break
            v = [(a-v[i]*b)%P for a,b in zip(v,echelon[i])]
    return echelon, used


def auxiliary(f, perm, n):
    d = len(f)
    M = d*n-n//6
    slots = [(i,j) for i,t in enumerate(perm) for j in range(n+1)
             if i<t or (i==t and j%2==0)]
    def entry(l,i,j):
        if l<j:
            return 0
        y = f[i][l-j]
        if i != perm[i]:
            y += (-1)**j*f[perm[i]][l-j]
        return y%P
    A = [[entry(l,i,j) for i,j in slots] for l in range(M)]
    assert all(not any(row) for row in A[1::2])
    B,_ = pivots(A[::2])
    free = sorted(set(range(len(slots)))-B.keys())
    assert len(free)>=len(slots)-(M+1)//2>0
    x = [int(i in free)*(i+1) for i in range(len(slots))]
    for i in sorted(B,reverse=True):
        x[i] = -sum(a*b for a,b in zip(B[i],x))%P
    assert all(sum(a*b for a,b in zip(x,row))%P==0 for row in A)
    ord0 = next(l for l in range(M,len(f[0]))
                if sum(y*entry(l,i,j) for y,(i,j) in zip(x,slots))%P)
    out = [[0]*(n+1) for _ in f]
    for y,(i,j) in zip(x,slots):
        out[i][j] = y
        out[perm[i]][j] = (-1)**j*y%P
    print(f"  slots={len(slots)}, equations={(M+1)//2}, rank={len(B)}, order={ord0}")
    return out


def derivatives(row,D,edges,perm,symmetric):
    # Compute whole polynomial rows Q_j, including at both evaluation points.
    d = len(row)
    traces = {t:[] for t in (3,-3)}
    for j in range(d+5):
        if symmetric:
            assert all(all((x-(-1)**(i+j)*row[perm[k]][i])%P==0
                           for i,x in enumerate(vv)) for k,vv in enumerate(row))
        for t,rows in traces.items():
            assert value(D,t)
            rows.append([value(f,t) for f in row])
        nxt = [[0]*(len(row[0])+len(D)-2) for _ in row]
        for i,f in enumerate(row):
            for k,x in enumerate(f):
                for a,y in enumerate(D):
                    if k+a:
                        nxt[i][k+a-1] += (k-j*a)*x*y
        for i,k,z in edges:
            for h,x in enumerate(row[i]):
                for a,y in enumerate(z):
                    nxt[k][h+a] += x*y
        inv = pow(j+1,-1,P)
        row = [[x*inv%P for x in f] for f in nxt]
    indices = [pivots(rows)[1] for rows in traces.values()]
    assert all(len(v)==d for v in indices)
    return [sum(v)-comb(d,2) for v in indices]


def stress():
    for family in ("common","sym0","symG","eight","real"):
        for r in (1,2):
            D,edges,basis = system(family,r)
            d = len(basis)
            assert d == (8 if r==1 else 34)
            f = jets(D,edges,basis,7*d+16)
            rank = len(pivots([[0]*j+z[:len(z)-j] for j in range(3) for z in f])[0])
            print(f"AB {family:7} d={d:2}, degree-2 jet rank {rank}/{3*d}")
            assert rank == ((12 if r == 1 else 27) if family == "real" else 3*d)
            if family in ("common","real"):
                continue
            perm = [basis.index(m[4:]+m[:4]) for m in basis]
            assert sum(i==j for i,j in enumerate(perm)) == (0 if r==1 else 4)
            row = auxiliary(f,perm,6)
            base = derivatives(row,D,edges,perm,True)
            paired = derivatives([multiply(a,[81,0,-18,0,1]) for a in row],D,edges,perm,True)
            single = derivatives([multiply(a,[9,-6,1]) for a in row],D,edges,perm,False)
            assert base == [0,0] and paired == [2*d,2*d] and single == [2*d,0]
            print(f"  pivot excess (+3,-3) original {base}, paired {paired}, single {single}")


def quadratic(mod, rad):
    """Elements x+y sqrt(rad) modulo mod."""
    class E:
        def __init__(self, x, y=0):
            self.x, self.y = x % mod, y % mod

        def __add__(self, z):
            if isinstance(z, int):
                return E(self.x+z,self.y)
            return E(self.x+z.x,self.y+z.y)

        __radd__ = __add__

        def __neg__(self):
            return E(-self.x,-self.y)

        def __sub__(self, z):
            return self + (-z)

        def __rsub__(self, z):
            return z + (-self)

        def __mul__(self, z):
            if isinstance(z, int):
                return E(self.x*z,self.y*z)
            return E(self.x*z.x+rad*self.y*z.y,self.x*z.y+self.y*z.x)

        __rmul__ = __mul__

        def __pow__(self, n):
            return prod([self]*n, start=E(1))

        def bar(self):
            return E(self.x,-self.y)

        def inv(self):
            return self.bar()*pow((self*self.bar()).x,-1,mod)

        def zero(self, m=mod):
            return self.x%m == self.y%m == 0
    return E


def cm_test(a, b):
    # One rational root followed by its two Legendre transforms.
    # Trace(bar(B+C*tau)*z)=0 fixes B:C from a primitive residue pair.
    p, digits = 5, 15
    modulus = p**digits
    E = quadratic(modulus,-3)
    tau = E(0,1)
    lam = (1+tau)*pow(2,-1,modulus)
    def evaluate(f, u):
        out = E(0)
        for n in reversed(range(2*digits)):
            c = f[n]*5**n
            out = out*u+c.numerator*pow(c.denominator,-1,modulus)
        return out
    def eq(h):
        return 16*h**3*(1+5*h)**3+(1+15*h+75*h*h)**2
    h = -1
    for _ in range(4):
        derivative = 48*h*h*(1+5*h)**2*(1+10*h)+30*(1+15*h+75*h*h)*(1+10*h)
        h = (h-eq(h)*pow(derivative,-1,modulus))%modulus
    assert eq(h)%modulus==0
    x = lam+tau*(p*h)
    seen = set()
    for _ in range(3):
        u = (x-lam)*tau.inv()
        assert u.zero(p) and not u.zero(p*p)
        seen.add((u.x,u.y))
        y = (1-x+x*x)
        assert (256*y**3-54000*(x*(1-x))**2).zero()
        t = E(u.x//p,u.y//p)
        z = evaluate(b,t)*evaluate(a,t).bar()
        assert z.zero(p) and not z.zero(p*p)
        # Intersect the trace kernel with the projected norm shell.
        matches = []
        for B,C in product(range(-9,10),range(-5,6)):
            if not (B or C):
                continue
            w = E(B,-C)*z
            if (w+w.bar()).zero():
                if any(3*A*A+5*(B*B+3*C*C)==432 for A in range(13)):
                    assert not (w-w.bar()).zero()
                    matches.append((B,C))
        assert matches and (not u.y or all(B*C for B,C in matches))
        x = (1-x).inv()
    assert len(seen)==3
    print("A p=5, D=-12, Newton and Legendre orbit, trace sign mod 5^15")


def neighbours():
    # Actual x-coordinates of odd cyclic kernels. Sums over +/- pairs in Velu.
    for p,rad,ell in [(19,-1,5),(41,-3,7)]:
        digits = 12
        modulus = p**digits
        E = quadratic(modulus,rad)
        def rhs(x):
            return x**3+A*x+B
        def double(x):
            return (3*x*x+A)**2*(4*rhs(x)).inv()-2*x
        def divpoly(x):
            f = rhs(x)
            a = 3*x**4+6*A*x*x+12*B*x-A*A
            b = x**6+5*A*x**4+20*B*x**3-5*A*A*x*x-4*A*B*x-8*B*B-A**3
            c = 32*f*f*b-a**3
            return c if ell==5 else c*a**3-128*f*f*b**3
        def velu(x):
            roots = [x,double(x)]
            if ell==7:
                roots.append(double(roots[-1]))
            assert len({(z.x%p,z.y%p) for z in roots}) == (ell-1)//2
            a = A-10*sum(3*z*z+A for z in roots)
            b = B-14*sum(5*z**3+3*A*z+2*B for z in roots)
            return 6912*a**3*(4*a**3+27*b*b).inv()
        A,B,j0 = (-1,0,1728) if ell==5 else (0,1,0)
        unit = E(-1) if ell==5 else (E(-1,1)*pow(2,-1,modulus))
        x0 = next(x for i,j in product(range(p),range(1,p)) for x in [E(i,j)]
                  if divpoly(x).zero(p) and (double(x)-unit*x).zero(p))
        for k in (1,2,3):
            A,B = (-1,p**k) if ell==5 else (p**k,1)
            x = x0
            for i in range(1,digits):
                m = p**i
                y = divpoly(x)
                slope = divpoly(x+m)-y
                x -= m*E(y.x//m,y.y//m)*E(slope.x//m,slope.y//m).inv()
            assert divpoly(x).zero()
            target = velu(x)
            assert (target-j0).zero(p**k) and (target.bar()-velu(x.bar())).zero()
            assert target.y and target.y % p**k == 0
            print(f"C p={p}, l={ell}, k={k}, conjugate difference valuation {v(target.y,p)}")
    assert {i for i in (1,5,7,11) if i%4==3 or i%3==2} == {5,7,11}


def log_bounds(n):
    """Enclose log(n) by positive rational atanh series after dyadic scaling."""
    def unit(x):
        u = (x-1)/(x+1)
        lo = 2*sum(u**(2*i+1)/(2*i+1) for i in range(20))
        return lo, lo+2*u**41/(41*(1-u*u))

    j = n.bit_length()-1
    return tuple(j*a+b for a, b in zip(unit(F(2)), unit(F(n, 2**j))))


def cutoff(r, rho, direction, *, kappa=4, g=4, theta=F(1), delta=F(1, 10), old=False):
    d = sum((j+1)**2*(r-j+1)**2 for j in range(r+1))
    h = sum(F(1, i) for i in range(1, 2*r+1))
    assert (d, h) == {1: (8, F(3, 2)), 2: (34, F(25, 12))}[r]
    gain = 1 - (1+g*theta)*delta
    assert gain > 0
    logs = log_bounds(2)
    values = []
    for i in range(2):
        log2 = logs[i]
        L = log_bounds(direction)[i]/2
        psi = 2*h*log2 if old else h
        a = rho*log2 + psi + L
        b = (kappa+9*r)*log2 + psi + 4*L
        # Opposite endpoint for the term subtracted.
        P = ((d-delta)**2*a - rho*(d-1-2*delta)*logs[1-i])/(2*delta)
        values.append(((d-1)*(P+log2)+theta*delta*b)/gain)
    return values


def check_obstruction():
    # Two explicit matrix identities over a split residue field, including a=0.
    def matmul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a*e+b*g) % q, (a*f+b*h) % q, (c*e+d*g) % q, (c*f+d*h) % q)

    def inverse(x):
        a, b, c, d = x
        u = pow(a*d-b*c, -1, q)
        return tuple(u*v % q for v in (d, -b, -c, a))

    q, p = 1009, 5
    s = (1, 0, 0, 11)
    y = (2, 1, 3, 2)
    h = (7, 0, 4, 9)
    for a, abar in ((0, 0), (3, 17)):
        mt = (a, 2, -p*5, abar)
        z = matmul(matmul(s, mt), inverse(s))
        yp = matmul(matmul(h, y), inverse(z))
        assert matmul(matmul(h, y), s) == matmul(matmul(yp, s), mt)
        recovered = matmul(matmul(inverse(yp), h), y)
        assert recovered == z and (z[0], z[3]) == (a, abar)
        assert (abar*z[0]-a*z[3]) % q == 0
    # For two different bases the two unknown diagonal scalings need not agree.
    mt = (3, 2, 7, 13)
    s2 = (1, 0, 0, 17)
    z = matmul(matmul(s2, mt), inverse(s))
    assert (mt[1]*mt[2]*z[0]*z[3] - mt[0]*mt[3]*z[1]*z[2]) % q == 0
    assert {a for a in (1, 5, 7, 11) if a % 4 == 3 or a % 3 == 2} == {5, 7, 11}
    for p in range(5, 200):
        if any(p % u == 0 for u in range(2, isqrt(p)+1)):
            continue
        if p % 3 == 2:
            assert pow(-3, (p-1)//2, p) == p-1
            assert len({x**3 % p for x in range(p)}) == p
            t = p**2
            n = t*t+t+1
            assert n // (3**v(n, 3)) > 1 and n % 2 == 1
            assert v(6912*t**3*(1+t)**3, p) == 6
            assert (1+3*t+3*t*t) % p == 1
        for ell, poly, coeff in ((5, (1, 0, 1), 2), (7, (1, 1, 1), 3)):
            a, b, c = poly
            roots = [x for x in range(ell) if (a*x*x+b*x+c) % ell == 0]
            assert len(roots) == 2 and (-coeff) % ell in roots
            if (ell == 5 and p % 4 == 3) or (ell == 7 and p % 3 == 2):
                assert ell != p and pow(roots[0], p, ell) == roots[1]
    print("C  diagonal and cross-ratio elimination, split kernels and residue classes")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required. Run without -O.")
    rational_model()
    cm_test(*taylor())
    variable_denominators()
    box_checks()
    stress()
    cutoff_table()
    neighbours()
    check_obstruction()
    print("PASS: Eisenstein and symmetric bounds")
