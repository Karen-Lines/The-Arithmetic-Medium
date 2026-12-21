# Class-2 density bound: Lean proof

Machine-checked theorem: in the inverse Collatz tree from 1 (children of v are 2v, and (v−1)/3 when v ≡ 4 mod 6 and v > 4), the number b_d of level-d nodes ≡ 2 (mod 3) satisfies

- N_d ≤ 4·b_d (q_d ≥ 1/4) for all d ≥ 9 — `TAM9.q_ge_one_quarter` (modulus 81)
- N_d ≤ 6·b_d (q_d ≥ 1/6) for all d ≥ 9 — `TAM8.six_b_ge_N` (modulus 27)
- N_d ≤ 7·b_d (q_d ≥ 1/7) for all d ≥ 9 — `TAM9.q_ge_one_seventh` (modulus 9)

Axioms: only Lean's standard axioms (propext, Classical.choice, Quot.sound). No sorry, no native_decide, no Mathlib.
Checked with Lean 4.36.0-rc2 on macOS, Dec 2026 (about 8 s).

The sharper bounds 0.319 ≤ q_d ≤ 0.345 (moduli 243–2187) are proven by computer-assisted certificates checked by `class2_bound.py` only; they are not yet in Lean.

## Files (md5)
- Mod27Certificate.lean — 287fb728144586aa444d1c14b57989c7
- TAM9Hpull.lean — 6306f56c97a33b4e3be002fccbbc0ea2
- TAM9Mod3k.lean — e0306a4be3204ddd45414458023be097

## Build (in this folder)
    lean -o Mod27Certificate.olean Mod27Certificate.lean
    LEAN_PATH=.:$(lean --print-libdir) lean -o TAM9Hpull.olean TAM9Hpull.lean
    LEAN_PATH=.:$(lean --print-libdir) lean TAM9Mod3k.lean
