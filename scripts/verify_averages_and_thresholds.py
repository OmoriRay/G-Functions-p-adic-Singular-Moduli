"""Full orbit means, threshold tests and two class polynomial algorithms."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial, gcd, inf, isqrt


# Certified complex interval arithmetic.
SCALE = 10**250
TERMS = 215
# A ball (x,y,r) means |Re(z)*SCALE-x| + |Im(z)*SCALE-y| <= r.
def add(u, v):
    return u[0]+v[0], u[1]+v[1], u[2]+v[2]


def times(u, n):
    return u[0]*n, u[1]*n, u[2]*abs(n)


def divide(u, n):
    return u[0]//n, u[1]//n, u[2]//n+3


def mul(u, v):
    x, y, r = u
    a, b, s = v
    e = (abs(x)+abs(y)+r)*s + (abs(a)+abs(b))*r
    return (x*a-y*b)//SCALE, (x*b+y*a)//SCALE, e//SCALE+3


def atan_inv(n):
    a, k, val = n, 0, 0
    while a <= SCALE:
        val += (-1)**k * (SCALE//((2*k+1)*a))
        a *= n*n
        k += 1
    return val, 0, k+1


PI = add(times(atan_inv(5), 16), times(atan_inv(239), -4))
ONE = (SCALE, 0, 0)


def exp_ball(z):
    w = divide(z, 1024)
    assert 4*(abs(w[0])+abs(w[1])+w[2]) <= SCALE
    t = ONE
    for k in range(175, 0, -1):
        t = add(ONE, divide(mul(t, w), k))
    assert 2*SCALE < 4**176*factorial(176)
    t = add(t, (0, 0, 1))
    for _ in range(10):
        t = mul(t, t)
    return t


def truncated_product(a, b):
    return [sum(a[k]*b[i-k] for k in range(i+1)) for i in range(len(a))]


def j_series():
    # q*j(q) = E4(q)^3 / prod(1-q^n)^24
    n = TERMS+2
    e4, sigma = [1]+[0]*(n-1), [0]*n
    for k in range(1, n):
        for i in range(k, n, k):
            e4[i] += 240*k**3
            sigma[i] += k
    delta, coeff = [1], truncated_product(e4, truncated_product(e4, e4))
    for i in range(1, n):
        val = -24*sum(sigma[k]*delta[i-k] for k in range(1, i+1))
        assert val % i == 0
        delta.append(val//i)
        coeff[i] -= sum(delta[k]*coeff[i-k] for k in range(1, i+1))
    assert coeff[:4] == [1, 744, 196884, 21493760]
    return coeff[1:]


SERIES = j_series()


def j_ball(D, a, b):
    w = (-isqrt(-D*SCALE*SCALE), -b*SCALE, 1)
    z = divide(mul(PI, w), a)
    q = exp_ball(z)
    # On |q|=1/10, |q*j(q)|<10^12 by E4 and the Euler product.
    # On |q|<1/200 the tail after q^TERMS has l1 norm <1/SCALE.
    assert 200*(isqrt(q[0]**2+q[1]**2)+1+q[2]) < SCALE
    assert 4*10**13*SCALE < 20**(TERMS+1)
    v = (0, 0, 0)
    for c in reversed(SERIES):
        x, y, r = mul(v, q)
        v = x+c*SCALE, y, r
    return add(add(v, exp_ball(times(z, -1))), (0, 0, 1))


def forms(D):
    for a in range(1, isqrt(-D//3)+1):
        for b in range(-a, a+1):
            c, rem = divmod(b*b-D, 4*a)
            if rem or gcd(a, b, c) != 1 or c < a:
                continue
            if b >= 0 or abs(b) < a < c:
                yield a, b


def integer(u):
    x, y, r = u
    n = (x+SCALE//2)//SCALE
    assert abs(y)+abs(x-n*SCALE) <= r and 2*r < SCALE
    return n


@cache
def H(D):
    """Coefficients in increasing order. Certify every rounding."""
    c = [ONE]
    for a, b in forms(D):
        root = times(j_ball(D, a, b), -1)
        c = [add(x, y) for x, y in zip([(0, 0, 0)] + c,
                                       [mul(t, root) for t in c] + [(0, 0, 0)])]
    assert len(c) > 1
    return tuple(map(integer, c))


def val(n, p):
    if not n:
        return inf
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def evaluate(c, t):
    z = 0
    for a in reversed(c):
        z = t*z + a
    return z


def shift(c, t):
    return tuple(sum(a*comb(i, j)*t**(i-j) for i, a in enumerate(c) if i >= j)
                 for j in range(len(c)))


def rational_roots(c, p, digits=18):
    """Separate all Z_p roots by removing content on each residue ball."""
    def visit(b, x, step):
        for i in range(p):
            if evaluate(b, i) % p:
                continue
            d = shift(b, i)
            if d[1] % p:
                r, modulus = i, p
                while modulus*step < p**digits:
                    r = (r - evaluate(b, r)*pow(d[1], -1, p)) % (modulus*p)
                    modulus *= p
                yield (x+step*r) % p**digits
            else:
                child = [a*p**j for j, a in enumerate(d)]
                content = gcd(*child)
                assert content and step < p**digits, "Insufficient precision to separate roots"
                yield from visit([a//content for a in child], x+step*i, step*p)
    roots = list(visit(c, 0, 1))
    assert len(set(roots)) == len(roots)
    assert all(evaluate(c, r) % p**digits == 0 for r in roots)
    return roots


def poly_product(a, b):
    out = [0]*(len(a)+len(b)-1)
    for j, u in enumerate(a):
        for k, v in enumerate(b):
            out[j+k] += u*v
    return out


def v(x, p):
    if not x:
        return inf
    if isinstance(x, F):
        return v(x.numerator, p) - v(x.denominator, p)
    n = 0
    while x % p == 0:
        n += 1
        x //= p
    return n


# A complex rectangle enclosed in an L1 ball. All endpoints use integer
# arithmetic. The division error is bounded from the residual, including
# uncertainty in both inputs. No floating point rounding decisions.
S = 10**240


class Ball:
    def __init__(self, a, b=0, r=0):
        self.a, self.b, self.r = a, b, r
        self.size = abs(a) + abs(b)

    def __add__(self, z):
        return Ball(self.a+z.a, self.b+z.b, self.r+z.r)

    def __sub__(self, z):
        return self + z.scale(-1)

    def scale(self, n, d=1):
        # Both coordinates and the radius can each lose up to one unit.
        return Ball(self.a*n//d, self.b*n//d, self.r*abs(n)//d + (3 if d != 1 else 0))

    def __mul__(self, z):
        a, b, c, d = self.a, self.b, z.a, z.b
        err = self.r*z.size + (self.size+self.r)*z.r
        return Ball((a*c-b*d)//S, (a*d+b*c)//S, err//S+3)

    def __truediv__(self, z):
        a, b, c, d = self.a, self.b, z.a, z.b
        den = c*c+d*d
        lo = max(abs(c), abs(d))-z.r
        assert lo > 0
        q = Ball(S*(a*c+b*d)//den, S*(b*c-a*d)//den)
        rem = self-q*z
        return Ball(q.a, q.b, 2*S*(rem.size+rem.r)//lo+1)

    def sq(self):
        return self*self

    def fourth(self):
        return self.sq().sq()

    def integer(self):
        n = (self.a+S//2)//S
        assert abs(self.a-n*S)+abs(self.b) <= self.r < S//2
        return n


THETA_ONE = Ball(S)


def atan(n):
    # Alternating series, 4^425 > 10^240.
    assert n**851 > S
    return Ball(sum((-1)**j*(S//((2*j+1)*n**(2*j+1))) for j in range(425)), 0, 426)


THETA_PI = (atan(2)+atan(3)).scale(4)


def theta_j(a, b, n):
    # q = exp(pi*i*tau), lambda = theta_2^4 / theta_3^4
    w = (THETA_PI*Ball(-isqrt(n*S*S), -b*S, 1)).scale(1, 256*a)
    assert w.size+w.r < S and factorial(161) > 3*S
    q = THETA_ONE
    for j in range(160, 0, -1):
        q = THETA_ONE + (w*q).scale(1, j)
    q = q + Ball(0, 0, 1)
    for _ in range(7):
        q = q.sq()
    assert 8*(q.size+q.r) < S and 8**(18*18) > 4*S
    # Build q^(j^2), q^(j*(j+1)) by successive odd/even jumps.
    square = tri = jump = THETA_ONE
    th3, half = THETA_ONE, THETA_ONE
    for _ in range(1, 18):
        jump = jump*q
        square = square*jump
        jump = jump*q
        tri = tri*jump
        th3, half = th3+square.scale(2), half+tri
    u = (half+Ball(0, 0, 1)).fourth()*q.scale(16)
    w = (th3+Ball(0, 0, 1)).fourth()
    z = u.sq()-u*w+w.sq()
    return (z*z.sq()).scale(256)/(u*w*(w-u)).sq()


def class_polys(limit):
    # Enumerate triples, grouping by discriminant, including nonmaximal orders.
    out = defaultdict(lambda: [THETA_ONE])
    for a in range(1, isqrt(limit//3)+1):
        for b in range(a+1):
            for c in range(a, (limit+b*b)//(4*a)+1):
                if gcd(a, b, c) != 1:
                    continue
                n = 4*a*c-b*b
                root = theta_j(a, b, n)
                pair = [root]
                if 0 < b < a < c:
                    pair.append(Ball(root.a, -root.b, root.r))
                for z in pair:
                    poly = out[n]
                    out[n] = [x-y*z for x, y in zip([Ball(0)]+poly, poly+[Ball(0)])]
    h = {n: [x.integer() for x in f] for n, f in out.items()}
    assert set(h) == {n for n in range(3, limit+1) if n % 4 in (0, 3)}
    assert h[3] == [0, 1] and h[4] == [-1728, 1] and h[15] == [-121287375, 191025, 1]
    print("theta class polynomials:", len(h), "roots:", sum(len(f)-1 for f in h.values()))
    return h


def convolution(a, b, count=None):
    n = len(a)+len(b)-1 if count is None else count
    out = [0]*n
    for i, x in enumerate(a[:n]):
        for j, y in enumerate(b[:n-i]):
            out[i+j] += x*y
    return out


def echelon(rows, p):
    piv = {}
    for row in rows:
        t = [a % p for a in row]
        for j in range(len(t)):
            if not t[j]:
                continue
            if j not in piv:
                u = pow(t[j], -1, p)
                piv[j] = [a*u % p for a in t]
                break
            u = t[j]
            t = [(a-u*b) % p for a, b in zip(t, piv[j])]
    return piv


def shifted(f, a, b=1):
    # b^degree H((a+X)/b)
    return [sum(comb(i, j)*f[i]*a**(i-j)*b**(len(f)-1-i) for i in range(j, len(f)))
            for j in range(len(f))]


def depths(f, a, b, p):
    g = shifted(f, a, b)
    hull = []
    for i, c in enumerate(g):
        if not c:
            continue
        y = v(c, p)
        while len(hull) >= 2:
            k, u = hull[-2]
            j, w = hull[-1]
            if (y-w)*(j-k) > (w-u)*(i-j):
                break
            hull.pop()
        hull.append((i, y))
    assert hull[0][0] == 0
    vals = [F(y-w, j-i) for (i, y), (j, w) in zip(hull, hull[1:]) for _ in range(j-i)]
    assert sum(vals) == v(g[0], p) and vals[-1] >= 0
    return vals


def field(n):
    b = max(i for i in range(1, isqrt(n)+1) if n % (i*i) == 0)
    t = n//(b*b)
    return t if t % 4 == 3 else 4*t


def local(h):
    # Newton polygons include nonrational roots, with multiplicity.
    assert depths(h[35], 2**20, 3, 2) == [15, 15]
    assert (1800**2+125) % 8 == 5 and shifted(h[35], 0) == [-125*2**30, 3600*2**15, 1]
    edges = {(p, d): depths(h[d], p**24, p+1, p)[0] for p in (2, 3) for d in (3, 4, 12, 16, 27, 36, 48, 64)}
    assert edges[2, 3] == edges[3, 3] == 24 and edges[2, 4] == 6 and edges[3, 4] == 3
    assert edges[3, 36] == F(3, 2) and edges[3, 48] == F(9, 2)
    print("wild discs (p,|D|) depths:", {k: str(x) for k, x in edges.items()})
    pairs = deep = fractional = 0
    for p, residue in ((13, 5), (19, 7)):
        roots = []
        contribution = F(0)
        mass = degree = 0
        for n, f in h.items():
            z = depths(f, 2*residue+p, 2, p)
            if n <= 220:
                mass += sum(z)
                degree += len(z)
                contribution += z[0]/len(z)
            for t in z:
                if t and n % p == 0:
                    assert t <= F(1, 2)
                    fractional += 1
                elif t:
                    assert t.denominator == 1 and pow(-n, (p-1)//2, p) == p-1
                    roots.append((n, t.numerator))
        assert degree == 444 and mass == {13: 222, 19: 156}[p]
        assert contribution/110 == {13: F(8373, 42350), 19: F(1154591, 7207200)}[p]
        print("p =", p, "X=220, U/log p:", mass, "mean T/(h log p):", contribution/110)
        for (n, t), (k, u) in combinations(roots, 2):
            m = min(t, u)
            assert n*k >= 4*p**(2*m-1)
            if field(n) == field(k):
                assert isqrt(n*k)**2 == n*k and isqrt(n*k) > p**(2*m-1)
                pairs += 1
                deep += m >= 2
    print("same-field pairs:", pairs, "m>=2:", deep, "ramified/high-layer roots:", fractional)
    assert (pairs, deep, fractional) == (3709, 0, 106)
    # Sharpness of the integer-factor step; no claim of CM realization.
    for p in (2, 3, 5, 13, 19):
        for m in range(1, 10):
            x = p**(2*m-1)
            assert ((x+1)**2-(x-1)**2)//4 == x
            for a in (F(m, 2*m-1), F(1), F(3, 2)):
                assert (2*m-1)*a >= m


def lattice(h):
    # p=13, maximal order with basis 1, (1+i)/2, pi,
    # (1+pi+i*(1+pi)/7)/2 where i^2=-7, pi^2=-13.
    # 7Q=(7a+c)^2+91*(2b+c)^2+13*c^2.
    limit = max(h)
    cnt, boxes, residues = Counter(), Counter(), Counter()
    for c in range(isqrt(7*limit//13)+1):
        # The displayed sum of three squares bounds both search ranges.
        bmax = (isqrt(7*limit//91)+c)//2
        amax = (isqrt(7*limit)+c)//7
        for b in range(-bmax, bmax+1):
            for a in range(-amax, amax+1):
                n = 7*a*a+2*a*c+15*c*c+52*b*(b+c)
                assert 7*n == (7*a+c)**2+91*(2*b+c)**2+13*c*c
                if (c, b, a) <= (0, 0, 0) or gcd(a, b, c) != 1 or n > limit or n % 13 == 0:
                    continue
                cnt[n] += 1
                y = pow(7*a+c, -1, 13)
                boxes[b*y % 13, c*y % 13] += 1
    for n, f in h.items():
        assert cnt[n] == (len(f)-1 if pow(-n, 6, 13) == 12 else 0)
        if cnt[n]:
            # All 169 classes over F_13[sqrt(2)], not just rational lifts.
            g = [x*13**j for j, x in enumerate(shifted(f, 5))]
            content = gcd(*g)
            g = [x//content % 13 for x in g]
            assert g[-1]
            for i, j in product(range(13), repeat=2):
                u = g
                while len(u) > 1:
                    a = b = 0
                    for x in reversed(u):
                        a, b = (a*i+2*b*j+x) % 13, (a*j+b*i) % 13
                    if a or b:
                        break
                    residues[i, j] += 1
                    u = [l*x % 13 for l, x in enumerate(u) if l]
                    assert any(u)
    assert sum(residues.values()) == sum(cnt.values())
    assert sorted(boxes.values()) == sorted(residues.values())
    assert Counter(boxes.values()) == {1: 38, 2: 28, 3: 77, 4: 21, 5: 5}
    assert sum(cnt.values()) == 434
    # Outside the small theta sample: x=(+/-1,13,0) give exact m=2.
    directions = []
    for a, b, c in ((1, 13, 0), (-1, 13, 0)):
        assert gcd(a, b, c) == 1 and (7*a+c) % 13
        n = 7*a*a+2*a*c+15*c*c+52*b*(b+c)
        assert n == 8795 and field(n) == 8795 and n > 13**3
        directions.append((F(b, 7*a+c), F(c, 7*a+c)))
    assert 1+min(v(x-y, 13) for x, y in zip(*directions)) == 2
    print("p=13 lattice vs residue factors:", sum(cnt.values()), "roots, level 2 histogram:",
          sorted(Counter(boxes.values()).items()))


def barriers(h):
    for L, M, r, s in ((2, 3, 3, 4), (6, 6, 2, 3), (3, 5, 1, 2)):
        mon = list(product(range(L+1), range(M+1)))
        for t in (0, 1, L*M//2, L*M, 2*L*M, 2*L*M+1):
            rows = ([comb(i, a)*comb(j, b)*x**(i-a)*z**(j-b)
                     if i >= a and j >= b else 0 for i, j in mon]
                    for a, b in mon if a*M+b*L < t
                    for x, z in product(range(r), range(s)))
            assert len(echelon(rows, 1013)) == sum((i//r)*M+(j//s)*L < t for i, j in mon)
    for p in (7, 19):
        # Each shifted rational function has its own poles:
        # equality of opposite poles would force p*(j-k)^2=4.
        assert all(p*j*j != 4 for j in range(-200, 201))
        for a in range(-10, 11):
            x = [F(2*t, 1-p*t*t) for t in range(a, a+4)]
            u, w, y, z = x
            # Avoid relying on a finite cross-ratio test for the proof.
            assert 3*(u-y)*(w-z) != 4*(u-z)*(w-y)
    count = 0
    for n, f in h.items():
        if len(f) == 2 and n*4 in h and n//field(n) % 2:
            x = -f[0]
            phi = [x**3-162000*x*x+8748000000*x-157464000000000,
                   1488*x*x+40773375*x+8748000000, 1488*x-162000-x*x, 1]
            r = [1]
            for _ in range(1 if n % 2 == 0 else 2 if n % 8 == 7 else 0):
                r = convolution(r, f)
            for _ in range({3: 3, 4: 2}.get(n, 1)):
                r = convolution(r, h[4*n])
            assert phi == r
            count += 1
        # Resultant multiplicativity for W=(14Y-5)^2(3Y+2). Compare multiplication determinant
        # via fraction-free elimination with homogeneous evaluation.
        poly = [50, -205, -28, 588]
        d = len(f)-1
        cols = []
        for i in range(d):
            z = [0]*i+poly+[0]*d
            for j in range(len(z)-1, d-1, -1):
                for l in range(d):
                    z[j-d+l] -= z[j]*f[l]
            cols.append(z[:d])
        prev = sign = 1
        for j in range(d-1):
            k = next(k for k in range(j, d) if cols[k][j])
            if k != j:
                cols[k], cols[j] = cols[j], cols[k]
                sign = -sign
            for i in range(j+1, d):
                for t in range(j+1, d):
                    a = cols[i][t]*cols[j][j]-cols[i][j]*cols[j][t]
                    assert a % prev == 0
                    cols[i][t] = a//prev
            prev = cols[j][j]
        assert sign*cols[-1][-1] == (-1)**d*shifted(f, 5, 14)[0]**2*shifted(f, -2, 3)[0]
    assert count == 9
    print("resultant checks:", len(h), "Phi_2 identities:", count)


def single_field():
    # In the basis (omega, pi, w), I*pi has coordinates (-2,-7,14).
    # Check the norm, content and the exact marked distance on the conic.
    def point(u):
        a, b, f = 1-52*u*u, 2*u, 1+52*u*u
        x, y, z = a-2*b, -7*b, 14*b
        n = 7*x*x+2*x*z+15*z*z+52*y*(y+z)
        assert gcd(a, b) == gcd(x, y, z) == 1 and (7*x+z) % 13
        assert n == 7*f*f and n % 4 == 3 and n % 49 and n % 13
        return n, F(b, a), F(y, 7*x+z), F(z, 7*x+z)

    sample = [91*j for j in range(1, 31)]+[91+7*13**j for j in range(2, 16)]
    for u, w in combinations(sample, 2):
        _, t, x, y = point(u)
        _, s, a, b = point(w)
        assert v(u-w, 13) == v(t-s, 13) == min(v(x-a, 13), v(y-b, 13))
    for numerator, denominator in ((3, 5), (1, 1), (2, 1)):
        # Use integer powers to round ceil((A+1)*log_13 N).
        u, last = 91, 0
        for step in range(3):
            n, t, _, _ = point(u)
            k, q = 0, 1
            target = n**(numerator+denominator)
            while q < target:
                q *= 13**denominator
                k += 1
            choices = [u+7*13**j for j in (k, k+1)]
            assert k > last and v(choices[0]-choices[1], 13) == k
            for j, w in enumerate(choices, k):
                m, s, _, _ = point(w)
                assert m > n and v(t-s, 13) == j
                assert 13**((1+j)*denominator) > n**numerator
            last = k+step%2
            u = choices[step%2]
    print("one field d=-7 at 13:", len(list(combinations(sample, 2))),
          "conic distances and 18 strict approximation steps")


def orbit_checks(h):
    # Compare every polynomial, then recover truncated and full sums
    # independently of the Newton polygon slopes by Gauss minima.
    assert len(h) == 180 and sum(len(f)-1 for f in h.values()) == 953
    for n, f in h.items():
        assert tuple(f) == H(-n)
    ties = ramified = empty = 0
    for p, residue in ((13, 5), (19, 7)):
        a, b = 2*residue+p, 2
        for n, f in h.items():
            g = shifted(f, a, b)
            z = depths(f, a, b, p)
            total, nearest = v(g[0], p), z[0]
            assert len(z) == len(f)-1
            assert nearest == max(F(total-v(c, p), i) for i, c in enumerate(g) if i and c)
            assert sum(z[1:]) == total-nearest
            empty += nearest == 0
            ties += nearest > 0 and z.count(nearest) > 1
            for cutoff in (F(1, 2), F(1), F(2), F(3)):
                assert min(v(c, p)+i*cutoff for i, c in enumerate(g) if c) == sum(
                    min(t, cutoff) for t in z)
            if n % p == 0 and nearest:
                k = v(isqrt(n//field(n)), p)
                m = 2*p**k if field(n) % p == 0 else (p+1)*p**(k-1)
                assert all(t == F(1, m) for t in z if t)
                ramified += not k
    assert (ties, empty, ramified) == (162, 172, 21)
    print("Fourier/theta agreement on 180 orders, 1440 truncations,",
          ties, "positive ties,", empty, "empty orbits,", ramified, "ramified orders")


def threshold_tests():
    # x,y model log_p N in increasing order. Test the two strict
    # inequalities separately, including the levels below the cutoff.
    grid = [F(i, 4) for i in range(1, 81)]
    counts = Counter()
    for start in range(1, 7):
        A = F(start, 2*start-1)
        B = 1/(2*A-1)
        data = [(x, m) for x in grid for m in range(1, 14) if m > A*x]
        assert A*B == start and (B, start) not in data and (B, start+1) in data
        growth = {x: B+(4*A-1)*(x-B) for x in grid}
        seen = Counter()
        for (x, n), (y, k) in combinations(data, 2):
            level = min(n, k)
            bound = 2*level-1
            total = x+y
            if total == 2*bound:
                seen["boundary"] += 1
            if total <= 2*bound:
                continue
            assert y > growth[x]
            if y <= 2*B:
                assert bound < 2*B
            if level >= start:
                # k <= n would force y < k/A <= 2*k-1 < (x+y)/2.
                assert x < y and n < k
                seen["ordered"] += 1
            elif n >= k:
                assert bound < y < k/A and y < B
                seen["tie" if n == k else "reversed"] += 1
        assert seen["ordered"] and seen["boundary"]
        if start > 1:
            assert seen["tie"] and seen["reversed"]
        counts.update(seen)
    print("threshold grid:", counts["ordered"], "ordered pairs at or above the cutoff,",
          counts["boundary"], "excluded equalities,", counts["tie"], "ties and",
          counts["reversed"], "reversals below it")


def elliptic_counterexample():
    for k in range(1, 6):
        u = 5**k
        directions = set()
        for t in range(1, u+1):
            if t % 5 == 0:
                continue
            a, b, f = t*t-20*u*u, 2*t*u, t*t+20*u*u
            n = 3*f*f
            assert a % 5 and v(b, 5) == k and n == 3*a*a+60*b*b
            assert n <= 1323*u**4 and 5**(9*(k+1)) > n*n
            directions.add(F(b, a))
        assert len(directions) == 4*u//5
    print("j=0 same-field directions and strict threshold passed")


def phi2(x):
    return [x**3-162000*x*x+8748000000*x-157464000000000,
            1488*x*x+40773375*x+8748000000,
            -x*x+1488*x-162000, 1]


def check_auxiliary():
    # Rational alpha = 5/14. For rational linear factors Y-a/b use
    # the primitive representative bY-a. Compute the integral norm.
    count = 0
    for n in range(3, 121):
        if n % 4 not in (0, 3):
            continue
        h = H(-n)
        degree = len(h)-1
        def cost(a, b):
            return sum(c*a**j*b**(degree-j) for j, c in enumerate(h))

        for power in (1, 2, 4):
            # Res(H,(14Y-5)^power*(3Y+2)) via determinant of multiplication.
            poly = [2, 3]
            for _ in range(power):
                poly = poly_product(poly, [-5, 14])
            cols = []
            for j in range(degree):
                f = [0]*j+poly
                while len(f) > degree:
                    leading = f.pop()
                    for t in range(degree):
                        f[len(f)-degree+t] -= leading*h[t]
                cols.append(f+[0]*(degree-len(f)))
            # Each bY-a contributes (-1)^degree times b^degree H(a/b).
            sign = (-1)**(degree*(power+1))
            assert determinant(cols) == sign*cost(5, 14)**power*cost(-2, 3)
            count += 1
    # Conductor one and ell=2: inert/ramified/split, with units.
    for n in (3, 4, 7, 8, 11, 19, 43):
        j = -H(-n)[0]
        horizontal = 1 if n % 2 == 0 else (2 if n % 8 == 7 else 0)
        units = {3: 3, 4: 2}.get(n, 1)
        result = [1]
        for _ in range(horizontal):
            result = poly_product(result, H(-n))
        for _ in range(units):
            result = poly_product(result, H(-4*n))
        assert phi2(j) == result
    print(f"C  {count} resultant factorizations, 7 modular polynomial identities")


def determinant(rows):
    a = [list(map(F, row)) for row in rows]
    ans = F(1)
    for j in range(len(a)):
        k = next(i for i in range(j, len(a)) if a[i][j])
        if j != k:
            a[k], a[j] = a[j], a[k]
            ans = -ans
        ans *= a[j][j]
        for i in range(j+1, len(a)):
            q = a[i][j]/a[j][j]
            a[i] = [x-q*y for x, y in zip(a[i], a[j])]
    return ans


def rank_mod(rows, p):
    pivots = {}
    for r in rows:
        row = [v % p for v in r]
        for j, v in enumerate(row):
            if v:
                if j in pivots:
                    row[:] = [(a-v*b) % p for a, b in zip(row, pivots[j])]
                else:
                    inv = pow(v, -1, p)
                    pivots[j] = [(a*inv) % p for a in row]
                    break
    return len(pivots)


def check_grid():
    for l, m, r, t in ((5, 4, 2, 3), (6, 5, 3, 2), (4, 4, 1, 2)):
        ij = list(product(range(l+1), range(m+1)))
        for tau in (F(1, 3), F(1, 2), F(4, 5), F(1), F(3, 2)):
            rows = []
            for x, y in product(range(1, r+1), range(1, t+1)):
                for a, b in ij:
                    if F(a, l)+F(b, m) < tau:
                        rows.append([comb(i, a)*comb(j, b)*x**(i-a)*y**(j-b)
                                     if i >= a and j >= b else 0 for i, j in ij])
            predicted = sum(F(i//r, l)+F(j//t, m) < tau for i, j in ij)
            assert rank_mod(rows, 1009) == predicted
    print("C  15 exact grid jet ranks mod 1009")


def check_average():
    bound = 220
    discs = {13: 5, 19: 7}
    pairs = same = 0
    for p, residue in discs.items():
        roots = []
        degree = mass = 0
        normalized = F(0)
        for n in range(3, bound+1):
            if n % 4 not in (0, 3):
                continue
            h = H(-n)
            # Nonintegral rational global center, integral in this disc.
            den = 2
            num = den*residue+p
            size = len(h)-1
            total = sum(c*num**j*den**(size-j) for j, c in enumerate(h))
            assert total != 0
            local = val(total, p)
            mass += local
            degree += size
            normalized += F(local, size)
            if pow(-n, (p-1)//2, p) != p-1:
                continue
            for x in rational_roots(h, p):
                if x % p != residue:
                    continue
                for y, m in roots:
                    assert x != y
                    depth = val(x-y, p)
                    assert n*m >= 4*p**(2*depth-1)
                    pairs += 1
                    if isqrt(n*m)**2 == n*m:
                        assert isqrt(n*m) > p**(2*depth-1)
                        same += 1
                roots.append((x, n))
        print(f"D  p={p}, X={bound}, h-sum={degree}, depth units={mass},"
              f" mean per root/log p={F(mass, degree)},"
              f" mean per D/log p={normalized/(bound//2)}")
        assert degree == 444 and mass == {13: 222, 19: 156}[p]
        assert normalized/(bound//2) == {13: F(667, 1320), 19: F(1211543, 3603600)}[p]
    assert (pairs, same) == (601, 18)
    for n in (7, 8):
        assert depths(H(-n), 5, 14, 13) == [1] and 13**5 > n**6
    print(f"D  {pairs} actual CM pairs, {same} same-field norm gaps")


def check_lattice():
    # Imaginary quaternions x*i+y*pi+z*i*pi with norm x^2+p(y^2+z^2).
    for p in (7, 11, 19):
        for m in range(1, 7):
            b = p**(m-1)
            v = (1, 2, 3)
            w = (2, 4+b, 6)
            u = (3, 6, 9+b)
            assert p*determinant([v, w, u]) == p**(2*m-1)
            def dot(x, y):
                return x[0]*y[0]+p*(x[1]*y[1]+x[2]*y[2])
            area2 = dot(v, v)*dot(w, w)-dot(v, w)**2
            assert area2 % p**(2*m-1) == 0
            # Square norm examples give nontrivial depths in the field gap.
            s = p**(2*m-1)
            v, w = (1, 0, 0), (1-s, 2*b, 0)
            norm_product = dot(v, v)*dot(w, w)
            assert norm_product == (1+s)**2
            assert (norm_product-dot(v, w)**2)//4 == s
            assert F(m, 2*m-1) * (2*m-1) == m
    # Count primitive vectors on the three nested congruence lattices.
    p, bound = 7, 12000
    reach = isqrt(bound)
    counts = []
    for m in (1, 2, 3):
        step = p**(m-1)
        count = 0
        for x in range(1, reach+1):
            if x % p == 0:
                continue
            r = isqrt((bound-x*x)//p)
            for y in range(-r+(x+r) % step, r+1, step):
                s = isqrt((bound-x*x)//p-y*y)
                for z in range(-s+(2*x+s) % step, s+1, step):
                    count += gcd(x, y, z) == 1
        counts.append(count)
    assert counts == [281333, 5743, 121]
    print("D  18 lattice volume and norm tests; primitive slice counts", counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    polynomials = class_polys(360)
    orbit_checks(polynomials)
    single_field()
    threshold_tests()
    check_auxiliary()
    check_grid()
    check_average()
    check_lattice()
    barriers(polynomials)
    local(polynomials)
    lattice(polynomials)
    elliptic_counterexample()
    print("PASS: averages and thresholds")
