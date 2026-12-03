# A Degree-11 Algebraic Surface with 430 Ordinary Double Points ($\mu(11) \ge 430$)

This repository provides a **fully machine-checked Lean 4 proof** (zero `sorry`, zero `native_decide`, standard Mathlib axioms only) and an independent 60-digit symbolic/numerical verifier for an explicit homogeneous degree-11 integer surface $S_{11} \subset \mathbb{P}^3(\mathbb{C})$ with **430 ordinary double points ($A_1$ nodes)** (298 real and 132 complex), improving the 1992 lower bound $\mu(11) \ge 425$ of S. V. Chmutov.

## Explicit Equation

$$S_{11}(x, y, z, w) = P_{11}(x, y, z) + (2z + w)\, Q_5(x^2 + y^2, z, w)^2 = 0$$

where:
- $P_{11}(x, y, z) = \operatorname{Re}\!\big((x + i y)^{11}\big) - (x^2 + y^2)^{11/2} T_{11}\!\left(\dfrac{z}{\sqrt{x^2 + y^2}}\right)$ is the $D_{11}$-symmetric arrangement of 11 planes through $(0 : 0 : 0 : 1)$,
- $Q_5(r^2, z, w) = -11(z - w) r^4 + 44(z^3 - 2 z w^2 - w^3) r^2 - 16(2 z^5 + 5 z^4 w - 6 z^3 w^2 - 14 z^2 w^3 - 9 z w^4 - 2 w^5)$.

## Decomposition of the 430 Ordinary Double Points

All 430 singularities lie in the affine chart $w = 1$ and form 40 $C_{11}$-orbits (1 axial point + 39 off-axis orbits on the reflection plane $y = 0$, each of size 11):

| Family | Defining Equations on $y = 0$ | Orbits on $y = 0$ | Nodes in $\mathbb{P}^3(\mathbb{C})$ | Real Nodes in $\mathbb{P}^3(\mathbb{R})$ |
|---|---|---|---|---|
| **Axial** | $(x, y, z, w) = (0, 0, -1, 1)$ | 1 (fixed) | **1** | 1 |
| **Family A** | $R_5(1, u) = 0,\; Q_5(x^2, u x, 1) = 0,\; z = u x$ | 25 | **275** | 231 |
| **Family B** | $25 x^4 + 132 x^3 + 172 x^2 + 88 x + 16 = 0,\; z = -x - 1$ | 4 | **44** | 22 |
| **Family C** | $P_{\text{ext}}(x) = 0,\; z = Z_{\text{ext}}(x)$ | 10 | **110** | 44 |
| **Total** | | **40** | **430** | **298** |

where $P_{\text{ext}}(x) = x^{10} + 4 x^8 + 176 x^7 + 112 x^6 + 704 x^5 + 6144 x^4 - 4864 x^2 + 1024$ is irreducible over $\mathbb{Q}$.

## Paper & Preprint

- **Zenodo Preprint (DOI):** [10.5281/zenodo.24801004](https://doi.org/10.5281/zenodo.24801004) ([record page](https://zenodo.org/records/24801004))
- **PDF:** [`paper/undecic_430_nodes.pdf`](paper/undecic_430_nodes.pdf) — *A Projective Undecic Surface with 430 Ordinary Double Points* (LaTeX source in [`paper/undecic_430_nodes.tex`](paper/undecic_430_nodes.tex), reflection-plane figure in [`paper/undecic_430_slice.pdf`](paper/undecic_430_slice.pdf)).

## Formal Verification (Lean 4)

```bash
cd lean
lake build Undecic430
lake env lean check_axioms.lean
```

Main theorem (`lean/Undecic430/Main.lean`):
```lean
theorem exists_430_A1_nodes_undecic :
    ∃ pts : Finset (ℂ × ℂ × ℂ), pts.card = 430 ∧ ∀ p ∈ pts, IsA1Node p
```

## Independent Verification (Python / SymPy + 60-digit `mpmath`)

```bash
python3 verify_430.py
```

## Author

Ivan Besevic (ESIEE-IT, Pontoise, France) · ORCID `0009-0004-4124-1465`
