# The Arithmetic Medium

**The reverse Collatz tree, studied level by level**

The Arithmetic Medium studies the Collatz map from the other direction: as a tree grown from 1 by two moves, *double* (n → 2n) and *trigger* (m → (m − 1)/3, allowed when m ≡ 4 mod 6 and m > 4). Each integer has an address (ST, OP): its stopping time and its odd part.

The current papers make exact, checkable statements about this tree: how its branching depends on residues, and how evenly its levels spread over residues modulo powers of 3. None of them claims a proof of the Collatz conjecture.

Every claim in the current papers carries one of three labels:

| Label | Meaning |
| --- | --- |
| **L1** | Exact arithmetic: proved in the paper, and checked by computer or in Lean |
| **L2** | Proved, but only as a consequence of a hypothesis that the paper states explicitly |
| **Open** | Not proved: a conjecture, with the evidence for it given |

---

## Current papers

| Paper | Status | What it establishes |
| --- | --- | --- |
| [The Six-Sheet Space](Papers/The_Six-Sheet_Space.tex) | L1, Lean-checked | How doubling and the trigger act on residues mod 6 and mod 18; which nodes branch; the ladder c → 4c + 1 of children, and its sheet cycle 1 → 5 → 3 |
| [Mod-3 Balance in the Reverse Collatz Tree](Papers/Mod3_Balance_Reverse_Collatz_Tree.tex) | L1 and L2, with an Open conjecture | An exact identity linking mod-3 balance of the tree's levels to their mod-9 split; data to depth 109 supporting square-root balance |
| [The Arithmetic Medium](Papers/Arithmetic_Medium.tex) | L1, Lean-checked | The tree and its two moves; the address (ST, OP); doubling adds one to the depth; trigger parents and children; the Hexagonal Lemma; the Parity Fulcrum of even perfect numbers; trajectory data for the first 100,000 primes |
| [The Definition of Number](Papers/The_Definition_of_Number.tex) | Essay | A viewpoint on numbers as slices of a binary process; no theorems claimed |

### How the current work relates to the literature

- The level sizes N_d of the tree are OEIS [A005186](https://oeis.org/A005186).
- A. Garcia-Labiad (preprint, November 2026) proves that N_d^(1/d) → (3 + √21)/6. He also shows that the successive ratios N_{d+1}/N_d converge if and only if the share of each level that is ≡ 2 mod 3 tends to 1/3.
- The Mod-3 Balance note turns that open question into one about the mod-9 split, and conjectures a square-root bound that would give the rate of convergence.

---

## Reproducing the results

**Lean.** [`Lean/SixSheet.lean`](Lean/SixSheet.lean) holds every theorem of the Six-Sheet paper, and [`Lean/ArithmeticMedium.lean`](Lean/ArithmeticMedium.lean) the L1 theorems of *The Arithmetic Medium*, stated over the natural numbers. Both need core Lean 4 only, with no Mathlib, and compile without errors, warnings or `sorry` under Lean 4.37.1:

```
lean Lean/SixSheet.lean
lean Lean/ArithmeticMedium.lean
```

**Python.** [`python/collatz_levels_deep.py`](python/collatz_levels_deep.py) produces every number in the Mod-3 Balance note. It compiles a short C routine, so it needs a C compiler; on macOS, run `xcode-select --install`.

```
python3 python/collatz_levels_deep.py 100
```

It walks the tree to the depth given, counts each level by residue mod 729, writes the counts to a CSV file, and checks the note's exact identities at every level as it goes. Depth 100 takes seconds on a laptop, and each further ten levels takes about ten times as long.

[`python/prime_gap_analysis.py`](python/prime_gap_analysis.py) reproduces the prime corral data in *The Arithmetic Medium*. Of the first 100,000 primes, 93.69% pass through 5 and 39.32% through 9232.

---

## Archive

The [`archive/`](archive/) folder keeps the project's earlier, exploratory papers as a record of how the ideas developed. They are not current claims. Each failed a specific check:

| Paper | Why it is archived |
| --- | --- |
| The Six-Sheet Space (first version) | The trigger is not well defined mod 6: from sheet 4 it lands on sheets 1, 3 and 5. Replaced by the revised paper. |
| The Reverse Collatz Theorem | Repeats *The Arithmetic Medium*; its Mass Gap limit is assumed, not proved. |
| The Crease | The scale 1/3200 is never derived. |
| The Shtuka in the Address | The shtuka and Frobenius it identifies are never defined. |
| The Modular Surface and the Krein Space | The scattering function's poles lie at ρ/2, not at the zeta zeros; the Krein link is a metaphor. |
| The BSD-Mersenne Bridge | States the Birch and Swinnerton-Dyer conjecture, which is open, as a theorem. |
| The Goldbach-Beal Hybrid | Rests on numerical coincidences between constants. |
| The Mersenne Ladder | Its digit facts are false: for p > 5, M_p ends in 1 or 7. |
| The Radical Spectrum | Mersenne triples have ABC quality below 1, which makes them ordinary, not maximal. |

Two ideas from these papers did not survive testing, and none of the current work relies on them:

- **The "Beal Shadow"** (depth additivity, ST(a) + ST(b) = ST(a + b)). It holds for only about 0.4% of all sums, coprime or not.
- **The tensor and Krein identifications.** No construction connects either one to the tree.

The earlier Lean files, Python scripts and figures are in the archive too. The Lean files have not yet been audited.

---

## Repository layout

```
Papers/      current papers (.tex, with PDFs)
Lean/        SixSheet.lean, ArithmeticMedium.lean
python/      collatz_levels_deep.py, prime_gap_analysis.py
archive/
  papers/    earlier papers
  lean/      earlier Lean files (not yet audited)
  python/    earlier scripts
  figures/   earlier figures
```

---

## Author and acknowledgments

Karen Lines, independent researcher, Victoria, BC, Canada.

AI tools helped draft the papers and run the computational checks. Every numerical statement in the current papers is produced by the code in this repository.

See [LICENSE](LICENSE) for terms of use.
