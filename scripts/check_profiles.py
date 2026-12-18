"""Compare the Python enumeration with the Lean kernel's intermediate lists."""
import ast
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from compressed import profiles

source = (here.parent / 'TSP' / 'Compressed.lean').read_text(encoding='utf8')
for h in (4, 6):
    raw = source.split(f'def shapes{h} : List Profile := ')[1].split('\n\n')[0]
    actual = ast.literal_eval(raw)
    expected = [(u, w, [(m, m+y) for m,y in options])
                for (u, options), w in profiles(h).items()]
    if actual != expected:
        raise SystemExit(f'Lean and Python disagree on the {h}-port profiles')
    print(f'All {len(actual)} profiles agree for {h} ports')


def direct(h):
    """Assign a bit to each internal edge, then force ports by parity.

    No symmetry reduction. The low 2h bits are the leaf-to-arm edges,
    followed by h arm-to-hub edges and the extra central bit for h=6.
    """
    from collections import Counter
    n = 2*h
    mask = (1 << n)-1
    best = [set() for _ in range(1 << n)]
    for bits in range(1 << (n+h+int(h == 6))):
        leaves = bits & mask
        edges = (bits >> n) & ((1 << h)-1)
        if h == 6:
            center = bits >> (n+h)
            counts = ((edges & 7).bit_count()+center,
                      (edges >> 3).bit_count()+center)
        else:
            counts = (edges.bit_count(),)
        if any(c % 2 for c in counts):
            continue
        mixed, ports = counts.count(2), 0
        for i in range(h):
            degree = ((leaves >> (2*i)) & 3).bit_count() + ((edges >> i) & 1)
            bit = degree % 2
            ports += bit
            mixed += degree+bit == 2
        best[leaves].add((mixed, ports))
    result = Counter()
    for leaves, choices in enumerate(best):
        # Scan costs in order. Among tied costs keep the maximum port count.
        if not choices:
            raise AssertionError('Missing completion')
        record = -h-3
        front = []
        for m, d in sorted(choices, key=lambda pair: (pair[0], -pair[1])):
            if d-m > record:
                record = d-m
                front.append((m, record))
        result[leaves.bit_count(), tuple(front)] += 1
    return result


for h in (4, 6):
    if direct(h) != profiles(h):
        raise SystemExit(f'Direct edge enumeration failed for {h} ports')
    print(f'Direct check passed on {2**(3*h+int(h==6))} internal edge strings')
