"""Exact parity-block envelopes. Standard Python, no random samples."""
from collections import Counter
from itertools import product
from math import comb
from functools import lru_cache
import sys

# left and right numerators, denominator, C,i,A,k for b=1/(C*x^i), v=A/x^k
ROWS = [(0, 9, 20, 1, 0, 5, 2), (9, 12, 20, 6, 2, 2, 3), (3, 5, 5, 15, 4, 1, 4)]


@lru_cache(None)
def profiles(h):
    """Enumerate ordered leaf parities. The pair at each arm has sum c."""
    counts = Counter()
    for cs in product(range(3), repeat=h):
        opts = set()
        for mask in product(range(2), repeat=h):
            if sum(mask) % 2:
                continue
            if h == 4:
                m = int(sum(mask) == 2)
            else:
                m = int(0 < sum(mask[:3]) < 3) + int(0 < sum(mask[3:]) < 3)
            d = 0
            for c, e in zip(cs, mask):
                p = (c+e) % 2
                m += int(c+e+p == 2)
                d += p
            opts.add((m, d-m))
        # Pareto order is valid throughout b <= 1 <= v.
        front = tuple(sorted((m, y) for m, y in opts if not any(
            a <= m and t >= y and (m, y) != (a, t) for a, t in opts)))
        counts[sum(cs), front] += 2**cs.count(1)
    assert sum(counts.values()) == 4**h
    return counts


def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def power(p, n):
    a = [1]
    for _ in range(n):
        a = mul(a, p)
    return a


def linear(a, b, n):
    return [comb(n, j)*a**(n-j)*b**j for j in range(n+1)]


def transformed(row, n, terms):
    """Homogeneous degree n, X = den*(1+t), Y = lo+hi*t."""
    lo, hi, den = row[:3]
    out = [0]*(n+1)
    for exp, coef in terms:
        assert 0 <= exp <= n and coef >= 0
        col = mul(linear(lo, hi, exp), linear(den, den, n-exp))
        out = [a+coef*b for a, b in zip(out, col)]
    return out


def envelope(h, row, num=1):
    """The row gives b = num/(C*x**i) and v = A/x**k."""
    lo, hi, den, C, i, A, k = row
    nodes = h + (1 if h == 4 else 2)
    shift = 0 if lo == 0 else k*h
    scale = (C*A)**(2*h+nodes)
    # Homogeneous leaf numerators. With lo=0 remove x^3 from each odd leaf.
    cut = 3 if lo == 0 else 0
    n0, n1 = k-i+2, 3-cut
    even = transformed(row, n0, [(0, C*A), (k-i+2, 3*num)])
    odd = transformed(row, n1, [(3-cut, C*A), (k-i+1-cut, 3*num)])
    degree = 10*h
    out = [0]*(degree+1)
    for (u, opts), weight in profiles(h).items():
        # Only the upper vertices vary over completions of a given stub string.
        n = degree - n0*(2*h-u) - n1*u
        choices = []
        for m, y in opts:
            exp = shift+cut*u-i*m-k*y
            coef = num**m*C**(nodes-m)*A**(nodes+y)
            choices.append(transformed(row, n, [(exp, coef)]))
        best = list(map(max, zip(*choices)))
        term = mul(mul(power(even, 2*h-u), power(odd, u)), best)
        assert len(term) == len(out)
        out = [a+weight*b for a, b in zip(out, term)]
    rhs = transformed(row, degree, [
        (shift-i*(h//2)+2*j, comb(3*h, j)*num**(h//2)*(scale//C**(h//2)))
        for j in range(3*h+1)])
    return out, rhs


def main():
    for idx, row in enumerate(ROWS):
        p, r = envelope(4, row)
        q, s = envelope(6, row)
        if idx < 2:
            for a, b in ((p, r), (q, s)):
                assert all(x < y for x, y in zip(a[2:], b[2:]))
                lo, hi, den = row[:3]
                left, right = (mul(c, linear(den, den, 2)) for c in (a, b))
                penalty = mul(b, linear(lo, hi, 2))
                margin = [5*(y-x)-t for x,y,t in zip(left, right, penalty)]
                assert min(margin) >= 0 and margin[-1] > 0
                assert a[:2] == b[:2] if idx == 0 else all(x < y for x,y in zip(a[:2], b[:2]))
        f = mul(power(p, 7), power(q, 2))
        g = mul(power(r, 7), power(s, 2))
        assert len(f) == len(g) == 401
        if idx == 0:
            assert g[:2] == f[:2]
            assert (g[2]-f[2])*20**2 == 120*9**2*g[0]
        assert all(x < y for x,y in zip(f[2 if idx==0 else 0:],g[2 if idx==0 else 0:]))
        if idx == 2:
            assert all(10000*x < 10535*y for x,y in zip(p,r))
            assert all(10000*x < 8775*y for x,y in zip(mul(p,q),mul(r,s)))
            assert 10535**5 * 8775**2 < 10000**7
            assert all(1000*x < 997*y for x,y in zip(f,g))
        print("interval", row[:3], "degree", len(f)-1, "equal indices",
              [j for j in range(len(f)) if f[j] == g[j]])
    # Use weighted AM-GM on the high rows. All operations are on integers.
    a, b, k = 105335, 83200, 100000
    assert a**46 * b**13 < k**59
    A, B = 105333, 83204
    assert k*A**499 * B**141 <= (k-1)*k**640
    for lo, hi in ((12, 19), (19, 20)):
        row = (lo, hi, 20, 151, 4, 1, 4)
        p, r = envelope(4, row, 10)
        q, s = envelope(6, row, 10)
        u, v, w = mul(p, s), mul(q, r), mul(r, s)
        assert len(u) == len(v) == len(w) == 101
        assert all(k*(46*b*x + 13*a*y) < 59*a*b*z for x,y,z in zip(u,v,w))
        assert all(k*(499*B*x + 141*A*y) < 640*A*B*z for x,y,z in zip(u,v,w))
        print("weighted interval", row[:3], "strict comparisons", len(u))
    print("profiles", [(h, len(profiles(h)), sum(profiles(h).values())) for h in (4,6)])
    from fractions import Fraction
    goal = {
        (7,2): (Fraction(1359,1339), Fraction(3011,2991), Fraction(871,866)),
        (46,13): (Fraction(8901,8770), Fraction(19721,19590), Fraction(22819,22688)),
        (499,141): (Fraction(96552,95131), Fraction(30560,30357), Fraction(247525,246104)),
    }
    for (i,j), expected in goal.items():
        ports, size = 4*i+6*j, 13*i+20*j
        pairs = Fraction(3*size, ports)
        limits = [1+1/(2*(unit*pairs+offset)) for unit,offset in [(3,4),(7,6),(8,8)]]
        print("mixture", (i,j), "ports", ports, "vertices", size, "stubs", 6*ports,
              "pairs per equation", pairs, "limits", *limits)
        assert tuple(limits) == expected
    assert goal[7,2][0] < goal[46,13][0] < goal[499,141][0]


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Use ordinary Python with assertions enabled.')
    main()
