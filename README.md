# The-Arithmetic-Medium

**Mapping the Discrete Topology of the Integers**

This repository contains the structural framework of the **Arithmetic Medium**, a domain-specific approach to number theory that shifts the focus from numerical magnitude to the topology of the Reverse Collatz tree. 

The work is presented through two standalone papers (L1/L2 partitioned for peer review) and a suite of Lean 4 formalizations and Python scripts that verify and visualize the structural claims.

---

## 📚 The Five Papers

### Paper 1: The Modular Surface and the Krein Space
*`papers/Modular_Surface_Krein.tex`*
Assumes the recent formal proof of the Riemann Hypothesis (Alpöge, 2026) and explores its structural consequences. Maps the continuous geometry of the zeros.

### Paper 2: The Arithmetic Medium
*`papers/Arithmetic_Medium.tex`*
Maps the discrete topology of the integers. The Reverse Collatz tree as a structural microscope to reveal the architecture of the primes.

### Paper 3: The Goldbach-Beal Hybrid
*`papers/Goldbach_Beal_Hybrid.tex`*
Synthesizes the additive constraint (Goldbach) and the exponential constraint (Beal) in the Mersenne primes. The Mersenne anchors (ratio 13.46) and the Riemann zeros (14.1347) are the two lines. The dyadic offset (0.6747) is the Goldbach reflection.

### Paper 4: The BSD-Mersenne Bridge
*`papers/The_BSD_Mersenne_Bridge.tex`*
The structural parallel between the Birch and Swinnerton-Dyer conjecture and the Mersenne Mass Gap Ratio. Both are the intersection of an additive constraint and a multiplicative constraint. The Weierstrass coefficients, the phase maps, the Rice divergence formulation, and the tetrahedron of spectrums.

### Paper 5: The Reverse Collatz Theorem
*`papers/The_Reverse_Collatz_Theorem.tex`*
The capstone. The Reverse Collatz Theorem: the tree is the structural foundation of the seven vertices (Riemann, Mersenne, BSD, Erdős, Yang-Mills, Hodge, Reverse Collatz). The theorem is the culmination of the Arithmetic Medium.

---

## 🗂️ Repository Structure

```text
.
├── papers/
│   ├── Modular_Surface_Krein.tex   # Paper 1: The continuous zeros
│   ├── Arithmetic_Medium.tex       # Paper 2: The discrete tree
│   ├── Goldbach_Beal_Hybrid.tex    # Paper 3: The mersenne anchor
│   ├── BDS_Mersenne_Bridge.tex     # Paper 4: The geometric anchor
│   └── Reverse_Collatz_Theorem.tex # Paper 5: The structure
├── lean/
│   ├── PrimeStructure.lean         # L1: Prime Parent, Goldbach, Twin Primes
│   ├── HexagonalLemma.lean         # L1: Beal Shadow, +3 offset 
│   ├── PerfectNumbers.lean         # L1: Parity Fulcrum, Mersenne Blueprint
│   ├── GrahamShortcut.lean         # L1: 2-adic forced trajectory
│   ├── BiorthogonalityTest.lean    # L2: Critical line structural theorem
│   ├── ThreeCorrals.lean           # L2: Structural channel definitions
│   ├── MersenneAnchor.lean              (the Mass Gap Ratio 14.458)
│   ├── TetrahedronSpectrums.lean        (the seven vertices)
│   ├── BSDWeierstrass.lean              (Weierstrass coefficients, discriminant)
│   └── BSDConjecture.lean               (the rank equality)
├── python/
│   ├── krein_riemann_bench.py      # Visualization of the Biorthogonality Test
│   ├── prime_gap_analysis.py       # Data analysis for twin primes and gaps
│   ├── python/mersenne_phase_map.py (the discrete anchors)
│   ├── python/bsd_phase_map.py      (the BSD phase map)
│   └── python/bsd_demonstration.py  (the structural parallel)
├── figures/
│   ├── biorthogonality_map.png     # The phase map (critical line)
│   ├── ricci_flow.png              # The swells and necks of the tree
│   ├── mersenne_phase_map_2d.png
│   ├── mersenne_phase_map_3d.png
│   ├── structural_ratios.png
│   ├── bsd_phase_map_2d.png
│   └── bsd_phase_map_3d.png
└── README.md                       # This file
