#!/usr/bin/env python3
"""
Deep census of the reverse Collatz tree, level by level, modulo 3^6 = 729.

Level d = all n >= 1 with ST(n) = d (OEIS A005186). For each level the script
records how many nodes fall in each residue class mod 729, then tests:

  * q_d - 1/3            (share of the level that is 2 mod 3; Garcia-Labiad: ratio convergence <=> q_d -> 1/3)
  * R_d - gamma          (successive ratio N_{d+1}/N_d against gamma = (3+sqrt 21)/6)
  * S_d                  (cumulative mod-9 imbalance in the exact identity
                          q_d - 1/3 = -(C + S_d) / (2 N_d))
  * max |Fourier| / sqrt(N_d) at denominators 3, 9, 27, 81, 243, 729

Conjecture under test: S_d = O(sqrt N_d), hence (q_d - 1/3) sqrt(N_d) and
(R_d - gamma) gamma^(d/2) stay bounded.

Usage:   python3 collatz_levels_deep.py [MAX_DEPTH] [WORKERS]
         defaults: MAX_DEPTH = 90, WORKERS = all cores.
Needs:   a C compiler (on macOS: xcode-select --install). Nothing else.
Rough cost: nodes visited ~ 4.8 * N_D, with N_D ~ 1.2638^D:
         D = 90 -> ~7e9 nodes, D = 100 -> ~7e10 nodes (about 10x per +10 levels).
Output:  a table on screen and collatz_levels_deep.csv (residue counts per level).
"""
import cmath, csv, math, os, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor

MOD = 729          # 3^6
SPLIT = 30         # level at which the tree is cut into independent subtrees

C_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define MOD 729
static int D;
static uint64_t *cnt;              /* cnt[t*MOD + r] */
static void walk(u128 v, int t) {
    cnt[(size_t)t*MOD + (unsigned)(v % MOD)]++;
    if (t == D) return;
    walk(v << 1, t + 1);
    if ((unsigned)(v % 6) == 4 && v > 4) walk((v - 1) / 3, t + 1);
}
int main(int argc, char **argv) {
    /* argv: D start_level then start nodes (decimal, < 2^64) */
    D = atoi(argv[1]); int s = atoi(argv[2]);
    cnt = calloc((size_t)(D + 1) * MOD, sizeof(uint64_t));
    for (int i = 3; i < argc; i++) walk((u128)strtoull(argv[i], 0, 10), s);
    for (int t = s; t <= D; t++) {
        printf("%d", t);
        for (int r = 0; r < MOD; r++) printf(" %llu", (unsigned long long)cnt[(size_t)t*MOD + r]);
        printf("\n");
    }
    return 0;
}
"""

def build_levels(upto):
    """Exact levels 0..upto in Python (small)."""
    levels, level = [], [1]
    for d in range(upto + 1):
        levels.append(level)
        nxt = []
        for x in level:
            nxt.append(2 * x)
            if x % 6 == 4 and x > 4:
                nxt.append((x - 1) // 3)
        level = nxt
    return levels

def main():
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 90
    W = int(sys.argv[2]) if len(sys.argv) > 2 else (os.cpu_count() or 4)
    if not (SPLIT < D <= 120):
        sys.exit("MAX_DEPTH must be between 31 and 120")
    tmp = tempfile.mkdtemp()
    src, exe = os.path.join(tmp, "walk.c"), os.path.join(tmp, "walk")
    open(src, "w").write(C_SRC)
    subprocess.run(["cc", "-O3", "-o", exe, src], check=True)

    levels = build_levels(SPLIT)
    counts = {}
    for d in range(SPLIT):                       # small levels: direct
        c = [0] * MOD
        for x in levels[d]:
            c[x % MOD] += 1
        counts[d] = c
    front = levels[SPLIT]
    chunks = [front[i::W * 4] for i in range(W * 4)]   # many small jobs balance the load
    chunks = [ch for ch in chunks if ch]
    print(f"depth {D}, {W} workers, {len(front)} subtrees from level {SPLIT}", flush=True)
    t0 = time.time()

    def run(ch):
        out = subprocess.run([exe, str(D), str(SPLIT)] + [str(x) for x in ch],
                             check=True, capture_output=True, text=True).stdout
        res = {}
        for line in out.splitlines():
            p = line.split()
            res[int(p[0])] = list(map(int, p[1:]))
        return res

    done = 0
    with ThreadPoolExecutor(max_workers=W) as ex:
        for res in ex.map(run, chunks):
            for t, c in res.items():
                if t in counts:
                    counts[t] = [u + v for u, v in zip(counts[t], c)]
                else:
                    counts[t] = c
            done += 1
            print(f"\r  {done}/{len(chunks)} jobs, {time.time()-t0:.0f}s", end="", flush=True)
    print()

    with open("collatz_levels_deep.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["level"] + [f"r{r}" for r in range(MOD)])
        for d in range(D + 1):
            w.writerow([d] + counts[d])

    analyse(counts, D)

def analyse(counts, D):
    g = (3 + math.sqrt(21)) / 6
    N, a, b, m, b2, b5, b8 = {}, {}, {}, {}, {}, {}, {}
    for d in range(D + 1):
        c = counts[d]
        N[d] = sum(c)
        a[d] = sum(c[r] for r in range(MOD) if r % 3 == 1)
        b[d] = sum(c[r] for r in range(MOD) if r % 3 == 2)
        m[d] = N[d] - a[d] - b[d]
        b2[d] = sum(c[r] for r in range(MOD) if r % 9 == 2)
        b5[d] = sum(c[r] for r in range(MOD) if r % 9 == 5)
        b8[d] = sum(c[r] for r in range(MOD) if r % 9 == 8)

    # exact checks
    assert all(N[d + 2] == N[d + 1] + b[d] for d in range(2, D - 1)), "a(N+2)=a(N+1)+q a(N) failed"
    d0 = 4
    def S(d):  # 3*S to stay in integers: f_j = b5 - b/3  ->  3 f_j = 3 b5 - b
        return sum(3 * b5[j] - b[j] for j in range(d0 - 1, d - 1)) + \
               3 * sum((-1) ** (d - j) * (b2[j] - b8[j]) for j in range(d0 - 1, d - 1))
    def C3(d):
        return (3 * m[d0] - N[d0]) + 3 * (-1) ** (d - d0) * (a[d0] - b[d0])
    for d in range(d0 + 1, D + 1):            # exact identity, integer form
        lhs = 6 * b[d] - 2 * N[d]             # 6 N (q - 1/3)
        rhs = -(C3(d) + S(d))                 # = -3 (C + S_d)
        assert lhs == rhs, f"identity failed at d={d}"
    print("exact checks passed: level recursion and the mod-3/mod-9 identity, all levels")

    def fourier_max(c, k):
        q = 3 ** k
        cc = [0] * q
        for r, v in enumerate(c):
            cc[r % q] += v
        best = 0.0
        for t in range(1, q):
            if t % 3 == 0:
                continue
            w = 2j * math.pi * t / q
            best = max(best, abs(sum(v * cmath.exp(w * r) for r, v in enumerate(cc) if v)))
        return best

    print()
    print(" d          N_d   (q-1/3)sqrtN  (R-g)g^(d/2)   S/sqrtN   max|F|/sqrtN at 3,9,27,81,243,729")
    for d in range(30, D):
        sq = math.sqrt(N[d])
        q = b[d] / N[d] - 1 / 3
        R = N[d + 1] / N[d] - g
        s = S(d) / 3 / sq
        fs = "  ".join(f"{fourier_max(counts[d], k) / sq:4.2f}" for k in range(1, 7)) if (d % 5 == 0 or d >= D - 3) else ""
        print(f"{d:2d} {N[d]:14d}   {q*sq:+8.3f}     {R*g**(d/2):+8.3f}    {s:+7.3f}   {fs}")
    print("\nConjecture predicts the three middle columns stay bounded (|values| of order 1).")

if __name__ == "__main__":
    main()
