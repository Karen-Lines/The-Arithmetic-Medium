#!/usr/bin/env python3
"""
TAM 5 -- rigorous bounds on the class-2 share q_d = b_d / N_d of the inverse Collatz tree.

Tree: root 1; children of v are 2v, and (v-1)/3 when v = 4 (mod 6) and v > 4.
Level d = integers with exactly d standard Collatz steps to 1 (OEIS A005186).

What this script proves (computer-assisted, exact integer/rational arithmetic):
  for every claim in CLAIMS, the inequality holds at EVERY level d >= d0.

Method (see REPORT.md, Section 3):
  * Model ("3-adic worst-case game" mod 3^k): the state at level t is
        X_t = (counts of units mod 3^k at level t-1, counts of units mod 3^k at level t, m_t),
    where m_t = number of multiples of 3 at level t.  The true tree moves X_t -> X_{t+1} by
    one admissible move: doubling permutes units mod 3^k (r -> 2r); every node w = 2 (mod 3)
    at level t-1 has exactly one odd grandchild (2w-1)/3 at level t+1, whose residue mod 3^(k-1)
    is fixed by w mod 3^k; the top 3-adic digit is unknown, so the game lets an adversary pick it.
  * A linear functional v is "worst-case pulled back" by Phi:  min over all adversary moves of
    v . X_{t+1}  =  Phi(v) . X_t  (exact, because the adversary's choice is a split of each class).
  * Let v_0 = the claim as a linear inequality (e.g. 6 b - N >= 0), v_{j+1} = Phi(v_j).
    If the true state X_{t0} has v_j . X_{t0} >= 0 for j = 0..n and
        v_{n+1} - sum_j mu_j v_j >= 0 coefficient-wise for some rationals mu_j >= 0,
    then K = {X >= 0 : v_j . X >= 0, j <= n} is invariant under every admissible move, so the
    true tree stays in K forever, and v_0 . X_t >= 0 (the claim) holds for all t >= t0.
  * Levels d0..t0 are checked directly.

Usage:
    python3 class2_bound.py            # verify the stored certificates (stdlib only)
    python3 class2_bound.py --search   # recompute certificates (needs numpy + scipy), then verify
Certificates live in class2_certificates.json next to this script.
"""
import json, os, sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_FILE = os.path.join(HERE, "class2_certificates.json")

# (name, kind, k, theta): kind q_lower: q_d >= theta ; q_upper: q_d <= theta ; m_upper: m_d/N_d <= theta
CLAIMS = [
    ("q >= 1/7   (mod 9)",    "q_lower", 2, "1/7"),
    ("q >= 1/6   (mod 27)",   "q_lower", 3, "1/6"),
    ("q >= 1/4   (mod 81)",   "q_lower", 4, "1/4"),
    ("q >= 0.30  (mod 243)",  "q_lower", 5, "3/10"),
    ("q >= 0.313 (mod 729)",  "q_lower", 6, "313/1000"),
    ("q <= 0.352 (mod 729)",  "q_upper", 6, "352/1000"),
    ("m/N <= 0.354 (mod 729)","m_upper", 6, "354/1000"),
    ("q >= 0.319 (mod 2187)", "q_lower", 7, "319/1000"),
    ("q <= 0.345 (mod 2187)", "q_upper", 7, "345/1000"),
]

# ---------------------------------------------------------------- tree
def levels(D):
    lev = [[1]]
    for _ in range(D):
        nxt = []
        for v in lev[-1]:
            nxt.append(2 * v)
            if v % 6 == 4 and v > 4:
                nxt.append((v - 1) // 3)
        lev.append(nxt)
    return lev

# ---------------------------------------------------------------- game mod 3^k
def setup(k):
    P, Q = 3 ** k, 3 ** (k - 1)
    units = [r for r in range(P) if r % 3]
    ui = {r: i for i, r in enumerate(units)}
    dbl = [ui[(2 * r) % P] for r in units]
    birth = []
    for r in units:
        if r % 3 != 2:
            birth.append(None)
            continue
        u = ((2 * r - 1) // 3) % Q          # child (2w-1)/3 mod 3^(k-1), fixed by w mod 3^k
        birth.append("dead" if u % 3 == 0 else [ui[u + j * Q] for j in range(3)])
    return dict(k=k, P=P, units=units, U=len(units), dbl=dbl, birth=birth)

def Phi(S, v):
    """Worst-case pullback: min over adversary moves of v.X_{t+1}, as a functional of X_t."""
    U = S["U"]
    al, be, ga = v[:U], v[U:2 * U], v[2 * U]
    al2 = []
    for i in range(U):
        bi = S["birth"][i]
        if bi is None:
            al2.append(0)
        elif bi == "dead":
            al2.append(ga)
        else:
            al2.append(min(be[j] for j in bi))
    be2 = [al[i] + be[S["dbl"][i]] for i in range(U)]
    return al2 + be2 + [ga]

def claim_functional(S, kind, theta):
    """Integer functional g with g.X >= 0  <=>  claim at the current level."""
    th = Fr(theta); num, den = th.numerator, th.denominator
    U = S["U"]
    if kind == "q_lower":   # den*b - num*N
        return [0] * U + [(den - num) if r % 3 == 2 else -num for r in S["units"]] + [-num]
    if kind == "q_upper":   # num*N - den*b
        return [0] * U + [(num - den) if r % 3 == 2 else num for r in S["units"]] + [num]
    if kind == "m_upper":   # num*N - den*m
        return [0] * U + [num] * U + [num - den]
    raise ValueError(kind)

def state(S, lev, t):
    P = S["P"]
    def cnt(xs):
        c = [0] * P
        for x in xs:
            c[x % P] += 1
        return c
    c0, c1 = cnt(lev[t - 1]), cnt(lev[t])
    return [c0[r] for r in S["units"]] + [c1[r] for r in S["units"]] + [sum(1 for x in lev[t] if x % 3 == 0)]

def dot(v, X):
    return sum(a * b for a, b in zip(v, X))

def direct_ok(kind, theta, lev, d):
    th = Fr(theta); N = len(lev[d])
    b = sum(1 for x in lev[d] if x % 3 == 2); m = sum(1 for x in lev[d] if x % 3 == 0)
    return {"q_lower": b >= th * N, "q_upper": b <= th * N, "m_upper": m <= th * N}[kind]

# ---------------------------------------------------------------- verification (stdlib only)
def verify(c, lev):
    assert c["t0"] >= 3 and c["d0"] <= c["t0"]   # the move rule is exact from level 3 on
    S = setup(c["k"])
    vs = [claim_functional(S, c["kind"], c["theta"])]
    n = c["n"]
    for _ in range(n + 1):
        vs.append(Phi(S, vs[-1]))
    mu = {int(j): Fr(x) for j, x in c["mu"].items()}
    assert all(m >= 0 for m in mu.values()) and all(0 <= j <= n for j in mu)
    # (1) invariance: v_{n+1} - sum mu_j v_j >= 0 coefficient-wise
    for coord in range(len(vs[0])):
        if vs[n + 1][coord] - sum(m * vs[j][coord] for j, m in mu.items()) < 0:
            return False, "invariance fails at coordinate %d" % coord
    # (2) true state at t0 lies in K
    X = state(S, lev, c["t0"])
    for j in range(n + 1):
        if dot(vs[j], X) < 0:
            return False, "true state at t0 not in K (functional %d)" % j
    # (3) direct check d0..t0
    for d in range(c["d0"], c["t0"] + 1):
        if not direct_ok(c["kind"], c["theta"], lev, d):
            return False, "direct check fails at d=%d" % d
    return True, "ok"

# ---------------------------------------------------------------- search (numpy + scipy)
def search(name, kind, k, theta, lev, nmax=300, window=40):
    import numpy as np
    from scipy.optimize import linprog
    S = setup(k)
    vs = [claim_functional(S, kind, theta)]
    Dmax = len(lev) - 1
    for _ in range(nmax):
        vs.append(Phi(S, vs[-1]))
        n = len(vs) - 2
        if n < 3:
            continue
        lo = max(0, n + 1 - window)
        base = vs[lo:n + 1]
        A = np.array(base, dtype=float).T
        sc = np.abs(A).max(axis=0); sc[sc == 0] = 1
        res = linprog(np.zeros(A.shape[1]), A_ub=A / sc, b_ub=np.array(vs[-1], dtype=float),
                      bounds=(0, None), method="highs")
        if res.status != 0:
            continue
        mu = {}
        for j, (x, s) in enumerate(zip(res.x, sc)):
            q = Fr(float(x / s)).limit_denominator(10 ** 12)
            if q > 0:
                mu[str(lo + j)] = str(q)
        ok = all(vs[-1][c] - sum(Fr(m) * vs[int(j)][c] for j, m in mu.items()) >= 0 for c in range(len(vs[0])))
        if not ok:
            continue
        t0 = next((t for t in range(3, Dmax + 1) if all(dot(v, state(S, lev, t)) >= 0 for v in vs[:-1])), None)
        if t0 is None:
            return None
        d0 = t0
        while d0 > 3 and direct_ok(kind, theta, lev, d0 - 1):
            d0 -= 1
        return dict(name=name, kind=kind, k=k, theta=theta, n=n, mu=mu, t0=t0, d0=d0)
    return None

def main():
    lev = levels(40)
    if "--search" in sys.argv or not os.path.exists(CERT_FILE):
        certs = []
        for (name, kind, k, theta) in CLAIMS:
            c = search(name, kind, k, theta, lev)
            if c is None:
                print("no certificate found for", name); continue
            certs.append(c)
        with open(CERT_FILE, "w") as f:
            json.dump(certs, f, indent=1)
    with open(CERT_FILE) as f:
        certs = json.load(f)
    print("%-26s %-8s %-9s %5s %4s %4s  %s" % ("claim", "kind", "theta", "k", "#fn", "t0", "result"))
    allok = True
    for c in certs:
        ok, msg = verify(c, lev)
        allok &= ok
        print("%-26s %-8s %-9s %5d %4d %4d  %s -> holds for all d >= %d" %
              (c["name"], c["kind"], c["theta"], c["k"], c["n"] + 1, c["t0"], msg if ok else "FAILED: " + msg, c["d0"]) if ok else
              "%-26s FAILED: %s" % (c["name"], msg))
    print("ALL CERTIFICATES VERIFIED" if allok else "SOME CERTIFICATE FAILED")

if __name__ == "__main__":
    main()
