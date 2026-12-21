#!/usr/bin/env python3
"""
TAM 5 -- check the mod-3^k move rules of class2_bound.py against the real inverse Collatz tree,
and check the level identities from the prompt. Standard library only; exact Python integers
(no int64, so no overflow at 2^63).

Checks, for k = 2..5 and t = 3..59:
  (a) the odd nodes at level t+1 are exactly (2w-1)/3 for w in level t-1 with w = 2 (mod 3), w > 2;
  (b) each such child's residue mod 3^(k-1) is determined by w mod 3^k  [((2(w mod 3^k)-1)/3) mod 3^(k-1)];
  (c) the even nodes at level t+1 are exactly 2v for v in level t.
Identities, for d up to 61:
  N_{d+2} = N_{d+1} + b_d  (d >= 2);  b_{d+1} = a_d + b8_{d-1},  a_{d+1} = b_d + b2_{d-1},
  m_{d+1} = m_d + b5_{d-1}  (d >= 3).
"""
D = 63
lev = [[1]]
for _ in range(D):
    nxt = []
    for v in lev[-1]:
        nxt.append(2 * v)
        if v % 6 == 4 and v > 4:
            nxt.append((v - 1) // 3)
    lev.append(nxt)

print("levels built: 0..%d, N_%d = %d" % (D, D, len(lev[D])))

for k in (2, 3, 4, 5):
    P, Q = 3 ** k, 3 ** (k - 1)
    bad = 0
    for t in range(3, 60):
        ws = [w for w in lev[t - 1] if w % 3 == 2 and w > 2]
        ch = sorted((2 * w - 1) // 3 for w in ws)
        if ch != sorted(x for x in lev[t + 1] if x % 2): bad += 1
        if any(((2 * w - 1) // 3) % Q != ((2 * (w % P) - 1) // 3) % Q for w in ws): bad += 1
        if sorted(x for x in lev[t + 1] if x % 2 == 0) != sorted(2 * v for v in lev[t]): bad += 1
    print("model rules, k=%d, t=3..59: %d mismatches" % (k, bad))

def cnt(d, mod, r): return sum(1 for x in lev[d] if x % mod == r)
N = [len(L) for L in lev]
a = [cnt(d, 3, 1) for d in range(D + 1)]; b = [cnt(d, 3, 2) for d in range(D + 1)]; m = [cnt(d, 3, 0) for d in range(D + 1)]
b2 = [cnt(d, 9, 2) for d in range(D + 1)]; b5 = [cnt(d, 9, 5) for d in range(D + 1)]; b8 = [cnt(d, 9, 8) for d in range(D + 1)]
fN = [d for d in range(0, 62) if N[d + 2] != N[d + 1] + b[d]]
fR = [d for d in range(1, 62) if (b[d + 1], a[d + 1], m[d + 1]) != (a[d] + b8[d - 1], b[d] + b2[d - 1], m[d] + b5[d - 1])]
print("N_{d+2} = N_{d+1} + b_d fails for d in 0..61 at:", fN)
print("residue recursions fail for d in 1..61 at:", fR)
