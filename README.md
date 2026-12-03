# A Degree-11 Algebraic Surface with 430 Ordinary Double Points ($\mu(11) \ge 430$)

This repository provides a **fully machine-checked Lean 4 proof** (zero `sorry`, zero `native_decide`, standard Mathlib axioms only) of **both existence and global completeness in $\mathbb{P}^3(\mathbb{C})$** for an explicit homogeneous degree-11 integer surface $S_{11} \subset \mathbb{P}^3(\mathbb{C})$ with **exact** singularity count **430 ordinary double points ($A_1$ nodes)** and zero other singularities anywhere in $\mathbb{P}^3(\mathbb{C})$, improving the previously best published lower bound $\mu(11) \ge 425$ of S. V. Chmutov (1992). An independent 60-digit symbolic/numerical verifier (`verify_430.py`) additionally certifies the real/complex split (**298 real** and **132 complex** nodes).

## Explicit Equation

$$S_{11}(x, y, z, w) = P_{11}(x, y, z) + (2z + w)\, Q_5(x^2 + y^2, z, w)^2 = 0$$

where:
- $P_{11}(x, y, z) = \operatorname{Re}\!\big((x + i y)^{11}\big) - (x^2 + y^2)^{11/2} T_{11}\!\left(\dfrac{z}{\sqrt{x^2 + y^2}}\right) = 1024 \prod_{k=0}^{10}\!\left(x \cos\frac{2\pi k}{11} + y \sin\frac{2\pi k}{11} - z\right)$ is the $D_{11}$-symmetric arrangement of 11 planes tangent to the cone $x^2 + y^2 = z^2$ through $(0 : 0 : 0 : 1)$,
- $Q_5(r^2, z, w) = -11(z - w) r^4 + 44(z^3 - 2 z w^2 - w^3) r^2 - 16(2 z^5 + 5 z^4 w - 6 z^3 w^2 - 14 z^2 w^3 - 9 z w^4 - 2 w^5)$.

## Decomposition of the 430 Ordinary Double Points

All 430 singularities lie in the affine chart $w = 1$ and form 40 $C_{11}$-orbits (1 axial point + 39 off-axis orbits on the reflection plane $y = 0$, each of size 11):

| Family | Defining Equations on $y = 0$ | Orbits on $y = 0$ | Nodes in $\mathbb{P}^3(\mathbb{C})$ | Real Nodes in $\mathbb{P}^3(\mathbb{R})$ |
|---|---|---|---|---|
| **Axial** | $(x, y, z, w) = (0, 0, -1, 1)$ | 1 (fixed) | **1** | 1 |
| **Family A** | $R_5(1, u) = 0,\; Q_5(x^2, u x, 1) = 0,\; z = u x$ | 25 | **275** | 231 |
| **Family B** | $25 x^4 + 132 x^3 + 172 x^2 + 88 x + 16 = 0,\; z = -x - 1$ | 4 | **44** | 22 |
| **Family C** | $P_{\text{ext}}(x) = 0,\; z = Z_{\text{ext}}(x)$ | 10 | **110** | 44 |
| **Total** | **Exact singular locus in $\mathbb{P}^3(\mathbb{C})$** | **40** | **430** | **298** |

where $P_{\text{ext}}(x) = x^{10} + 4 x^8 + 176 x^7 + 112 x^6 + 704 x^5 + 6144 x^4 - 4864 x^2 + 1024$ is irreducible over $\mathbb{Q}$.

## Paper & Preprint

- **Zenodo Preprint (v2 DOI):** [10.5281/zenodo.24801511](https://doi.org/10.5281/zenodo.24801511) ([record page](https://zenodo.org/records/24801511)) · Concept DOI (all versions): [10.5281/zenodo.24801003](https://doi.org/10.5281/zenodo.24801003)
- **PDF:** [`paper/undecic_430_nodes.pdf`](paper/undecic_430_nodes.pdf) — *A Projective Undecic Surface with 430 Ordinary Double Points* (LaTeX source in [`paper/undecic_430_nodes.tex`](paper/undecic_430_nodes.tex), reflection-plane figure in [`paper/undecic_430_slice.pdf`](paper/undecic_430_slice.pdf)).

## Formal Verification (Lean 4)

```bash
cd lean
lake build Undecic430
lake env lean check_axioms.lean
```

Main exactness theorem (`lean/Undecic430/Completeness.lean`), proving both **430 distinct $A_1$ nodes** and **zero other singularities anywhere in $\mathbb{P}^3(\mathbb{C})$**:
```lean
theorem undecic_exact_430_A1_nodes :
    ∃ pts : Finset (ℂ × ℂ × ℂ), pts.card = 430 ∧
      (∀ p ∈ pts, IsA1Node p) ∧
      (∀ x y z w : ℂ, IsProjSingular x y z w ↔
        ∃ c : ℂ, c ≠ 0 ∧ ∃ p ∈ pts, (x, y, z, w) = (c * p.1, c * p.2.1, c * p.2.2, c))
```

All partial derivatives (both affine 1st/2nd derivatives in `Surface.lean` and homogeneous 1st derivatives `S11_x, S11_y, S11_z, S11_w` in `Completeness.lean`) are formally proved equal to Mathlib's analytic `HasDerivAt` derivatives. Every exported theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Independent Verification (Python / SymPy + 60-digit `mpmath`)

```bash
python3 verify_430.py
```

Independently verifies the 102-monomial polynomial, all 430 pure-$A_1$ nodes, and the exact real/complex split (`298` real + `132` complex).

## Author

Ivan Besevic (ESIEE-IT, Pontoise, France) · ORCID `0009-0004-4124-1465`
