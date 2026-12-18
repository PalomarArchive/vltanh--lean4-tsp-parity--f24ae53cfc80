"""A rational lower certificate at x = 79/80. No optimizer or logarithms."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compressed import profiles

x = F(79, 80)


def lower(h, z, v):
    """Fixed completion, then value and logarithmic gradient in (z,v)."""
    even, odd = 1+3*x*x*z, x**3+3*x*z
    total = dz = dv = F(0)
    for (u, opts), weight in profiles(h).items():
        # First Pareto option minimizes m and then maximizes d at fixed m.
        m, diff = opts[0]
        d = m+diff
        term = (weight * even**(2*h-u) * odd**u *
                z**(m-h//2) * v**(d-h//2) / (1+x*x)**(3*h))
        total += term
        dz += term*(m-h//2 + (2*h-u)*3*x*x*z/even + u*3*x*z/odd)
        dv += term*(d-h//2)
    return total, dz/total, dv/total


def verify(p, q, Z, V):
    for i, j in product((-1, 1), repeat=2):
        z, v = F(Z+10*i, 10**6), F(V+100*j, 10**6)
        a, az, av = lower(4, z, v)
        b, bz, bv = lower(6, z, v)
        assert a**p*b**q > F(2001, 2000)
        assert 0 < i*(p*az+q*bz) < F(1, 25)
        assert 0 < j*(p*av+q*bv) < F(1, 25)
        assert F(10,Z-10)+F(100,V-100) < F(1, 3000)
    assert F(1, 2001) > F(1, 25*3000)
    print('Fixed-cut obstruction for powers', (p,q), 'verified in all four quadrants')


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Use ordinary Python with assertions enabled.')
    verify(1, 0, 66837, 1056712)
    verify(85, 24, 66249, 1054863)
    limit = 1+1/(2*(9*F(13*85+20*24, 4*85+6*24)+4))
    assert limit == F(16443, 16201)
    assert F(8901, 8770) < F(96552, 95131) < limit
    print('Ceiling for these two blocks and common weights', limit)
