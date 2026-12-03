import Undecic430.Surface
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.ComputeDegree

/-!
# Families A (25 orbits) and B (4 orbits) on the reflection plane `y = 0`

This module proves:
1. `card_roots_toFinset_of_bezout`: any degree-`n` polynomial over `ℂ` satisfying
   `A * P + B * P' = 1` has exactly `n` distinct complex roots.
2. Family A (`25` distinct off-axis `A_1` nodes on `y = 0`, `R5(u) = Q_u(x) = 0`, `z = u * x`).
3. Family B (`4` distinct off-axis `A_1` nodes on `y = 0`, `P_L0(x) = 0`, `z = -x - 1`).
4. Disjointness of Family A and Family B.
-/

namespace Undecic430

open Complex Polynomial

/-- Any polynomial `P : Polynomial ℂ` of degree `n` with `A * P + B * derivative P = 1`
    has exactly `n` distinct complex roots. -/
theorem card_roots_toFinset_of_bezout (P A B : Polynomial ℂ) (n : ℕ)
    (hdeg : P.natDegree = n) (hbez : A * P + B * Polynomial.derivative P = 1) :
    P.roots.toFinset.card = n := by
  have hcop : IsCoprime P (Polynomial.derivative P) := ⟨A, B, hbez⟩
  have hsep : P.Separable := hcop
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : P.roots.card = P.natDegree := by
    rw [← Polynomial.splits_iff_card_roots]
    exact IsAlgClosed.splits P
  rw [Multiset.toFinset_card_of_nodup hnodup, hcard, hdeg]

lemma eval_ne_zero_of_bezout {P A B f : ℂ} (hP : P = 0) (h : A * f + B * P = 1) : f ≠ 0 := by
  intro hf
  rw [hf, hP, mul_zero, mul_zero, add_zero] at h
  exact zero_ne_one h

/-! ### Polynomials `R5`, `Q_u`, and `P_L0` -/

noncomputable def R5Poly : Polynomial ℂ :=
  Polynomial.C (32 : ℂ) * Polynomial.X ^ 5 + Polynomial.C (16 : ℂ) * Polynomial.X ^ 4 + Polynomial.C (-32 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (-12 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (6 : ℂ) * Polynomial.X + Polynomial.C (1 : ℂ)

def R5_eval (u : ℂ) : ℂ :=
  (32 : ℂ) * u ^ 5 + (16 : ℂ) * u ^ 4 + (-32 : ℂ) * u ^ 3 + (-12 : ℂ) * u ^ 2 + (6 : ℂ) * u + (1 : ℂ)

lemma R5Poly_eval (u : ℂ) : R5Poly.eval u = R5_eval u := by
  unfold R5Poly R5_eval
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

lemma R5Poly_natDegree : R5Poly.natDegree = 5 := by
  unfold R5Poly
  compute_degree!

lemma R5Poly_deriv_eval (u : ℂ) : (Polynomial.derivative R5Poly).eval u = (160 : ℂ) * u ^ 4 + (64 : ℂ) * u ^ 3 + (-96 : ℂ) * u ^ 2 + (-24 : ℂ) * u + (6 : ℂ) := by
  unfold R5Poly
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, zero_mul, add_zero, zero_add]
  ring

theorem R5Poly_roots_card : R5Poly.roots.toFinset.card = 5 := by
  refine card_roots_toFinset_of_bezout R5Poly
    (Polynomial.C ((-80 : ℂ) / (11 : ℂ)) * Polynomial.X ^ 3 + Polynomial.C ((-12 : ℂ) / (11 : ℂ)) * Polynomial.X ^ 2 + Polynomial.C ((36 : ℂ) / (11 : ℂ)) * Polynomial.X + Polynomial.C ((2 : ℂ) / (11 : ℂ)))
    (Polynomial.C ((16 : ℂ) / (11 : ℂ)) * Polynomial.X ^ 4 + Polynomial.C ((4 : ℂ) / (11 : ℂ)) * Polynomial.X ^ 3 + Polynomial.C ((-14 : ℂ) / (11 : ℂ)) * Polynomial.X ^ 2 + Polynomial.C ((-2 : ℂ) / (11 : ℂ)) * Polynomial.X + Polynomial.C ((3 : ℂ) / (22 : ℂ)))
    5 R5Poly_natDegree ?_
  apply Polynomial.funext
  intro t
  simp only [eval_add, eval_mul, eval_one, R5Poly_eval, R5Poly_deriv_eval]
  simp only [eval_pow, eval_C, eval_X]
  unfold R5_eval
  ring

/-- `Q_u(x) = Q5(x^2, u*x, 1)` as a degree-5 polynomial in `x` over `ℂ`. -/
noncomputable def QuPoly (u : ℂ) : Polynomial ℂ :=
  Polynomial.C ((-32 : ℂ) * u ^ 5 + (44 : ℂ) * u ^ 3 + (-11 : ℂ) * u) * Polynomial.X ^ 5 + Polynomial.C ((-80 : ℂ) * u ^ 4 + (11 : ℂ)) * Polynomial.X ^ 4 + Polynomial.C ((96 : ℂ) * u ^ 3 + (-88 : ℂ) * u) * Polynomial.X ^ 3 + Polynomial.C ((224 : ℂ) * u ^ 2 + (-44 : ℂ)) * Polynomial.X ^ 2 + Polynomial.C ((144 : ℂ) * u) * Polynomial.X + Polynomial.C ((32 : ℂ))

lemma QuPoly_eval (u x : ℂ) : (QuPoly u).eval x = Q5 (x ^ 2) (u * x) 1 := by
  unfold QuPoly Q5
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

lemma QuPoly_deriv_eval (u x : ℂ) :
    (Polynomial.derivative (QuPoly u)).eval x = ((-160 : ℂ) * u ^ 5 + (220 : ℂ) * u ^ 3 + (-55 : ℂ) * u) * x ^ 4 + ((-320 : ℂ) * u ^ 4 + (44 : ℂ)) * x ^ 3 + ((288 : ℂ) * u ^ 3 + (-264 : ℂ) * u) * x ^ 2 + ((448 : ℂ) * u ^ 2 + (-88 : ℂ)) * x + ((144 : ℂ) * u) := by
  unfold QuPoly
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, zero_mul, add_zero, zero_add]
  ring

lemma c5_ne_zero_of_R5 {u : ℂ} (hu : R5_eval u = 0) :
    -32 * u ^ 5 + 44 * u ^ 3 - 11 * u ≠ 0 := by
  refine eval_ne_zero_of_bezout hu (A := ((6208 : ℂ) / (859 : ℂ)) * u ^ 4 + ((2336 : ℂ) / (859 : ℂ)) * u ^ 3 + ((-5576 : ℂ) / (859 : ℂ)) * u ^ 2 + ((-1036 : ℂ) / (859 : ℂ)) * u + ((566 : ℂ) / (859 : ℂ)))
    (B := ((6208 : ℂ) / (859 : ℂ)) * u ^ 4 + ((-768 : ℂ) / (859 : ℂ)) * u ^ 3 + ((-7520 : ℂ) / (859 : ℂ)) * u ^ 2 + ((1072 : ℂ) / (859 : ℂ)) * u + (1 : ℂ)) ?_
  unfold R5_eval; ring

lemma QuPoly_natDegree {u : ℂ} (hu : R5_eval u = 0) : (QuPoly u).natDegree = 5 := by
  have hc5 := c5_ne_zero_of_R5 hu
  have h5 : (QuPoly u).coeff 5 = -32 * u ^ 5 + 44 * u ^ 3 - 11 * u := by
    unfold QuPoly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num; ring
  have hle : (QuPoly u).natDegree ≤ 5 := by
    unfold QuPoly
    compute_degree!
  have hge : 5 ≤ (QuPoly u).natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [h5]; exact hc5)
  omega

theorem QuPoly_roots_card {u : ℂ} (hu : R5_eval u = 0) : (QuPoly u).roots.toFinset.card = 5 := by
  refine card_roots_toFinset_of_bezout (QuPoly u)
    (Polynomial.C (((-1941285237955 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((-1124021671495 : ℂ) / (92268768248 : ℂ)) * u ^ 3 + ((-1624365732445 : ℂ) / (1014956450728 : ℂ)) * u ^ 2 + ((1480277003475 : ℂ) / (507478225364 : ℂ)) * u + ((1629162706165 : ℂ) / (4059825802912 : ℂ))) * Polynomial.X ^ 3 + Polynomial.C (((906498006165 : ℂ) / (11533596031 : ℂ)) * u ^ 4 + ((78296305902813 : ℂ) / (1014956450728 : ℂ)) * u ^ 3 + ((-6368525865665 : ℂ) / (2029912901456 : ℂ)) * u ^ 2 + ((-2833119075019 : ℂ) / (184537536496 : ℂ)) * u + ((-8218340994605 : ℂ) / (4059825802912 : ℂ))) * Polynomial.X ^ 2 + Polynomial.C (((-2500984770508 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((-2924434361920 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((98700796915 : ℂ) / (11533596031 : ℂ)) * u ^ 2 + ((3867524065335 : ℂ) / (507478225364 : ℂ)) * u + ((1452067508785 : ℂ) / (2029912901456 : ℂ))) * Polynomial.X + Polynomial.C (((-16465556503152 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((-31999635177957 : ℂ) / (253739112682 : ℂ)) * u ^ 3 + ((1529674966035 : ℂ) / (253739112682 : ℂ)) * u ^ 2 + ((18644340496851 : ℂ) / (1014956450728 : ℂ)) * u + ((4431308425597 : ℂ) / (2029912901456 : ℂ))))
    (Polynomial.C (((388257047591 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((224804334299 : ℂ) / (92268768248 : ℂ)) * u ^ 3 + ((324873146489 : ℂ) / (1014956450728 : ℂ)) * u ^ 2 + ((-296055400695 : ℂ) / (507478225364 : ℂ)) * u + ((-325832541233 : ℂ) / (4059825802912 : ℂ))) * Polynomial.X ^ 4 + Polynomial.C (((-4910694062559 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((-19250379552053 : ℂ) / (1014956450728 : ℂ)) * u ^ 3 + ((141873009749 : ℂ) / (184537536496 : ℂ)) * u ^ 2 + ((7650705614055 : ℂ) / (2029912901456 : ℂ)) * u + ((2017901635417 : ℂ) / (4059825802912 : ℂ))) * Polynomial.X ^ 3 + Polynomial.C (((1067064870107 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((1641567541925 : ℂ) / (507478225364 : ℂ)) * u ^ 3 + ((-3604717448517 : ℂ) / (1014956450728 : ℂ)) * u ^ 2 + ((-3016779821223 : ℂ) / (2029912901456 : ℂ)) * u + ((-11783518536 : ℂ) / (126869556341 : ℂ))) * Polynomial.X ^ 2 + Polynomial.C (((8737098806126 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((17015788424585 : ℂ) / (253739112682 : ℂ)) * u ^ 3 + ((-412092316320 : ℂ) / (126869556341 : ℂ)) * u ^ 2 + ((-10758156308689 : ℂ) / (1014956450728 : ℂ)) * u + ((-2663817743713 : ℂ) / (2029912901456 : ℂ))) * Polynomial.X + Polynomial.C (((1941277176634 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((4629651144573 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((1614237843139 : ℂ) / (126869556341 : ℂ)) * u ^ 2 + ((-3591771305411 : ℂ) / (507478225364 : ℂ)) * u + ((-1231271012127 : ℂ) / (1014956450728 : ℂ))))
    5 (QuPoly_natDegree hu) ?_
  apply Polynomial.funext
  intro t
  simp only [eval_add, eval_mul, eval_one, QuPoly_eval, QuPoly_deriv_eval]
  simp only [eval_pow, eval_C, eval_X]
  unfold Q5
  unfold R5_eval at hu
  linear_combination ((((4610514177165 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((143376522489 : ℂ) / (11533596031 : ℂ)) * u ^ 3 + ((-352702904423 : ℂ) / (46134384124 : ℂ)) * u ^ 2 + ((-728859612159 : ℂ) / (184537536496 : ℂ)) * u + ((325832541233 : ℂ) / (369075072992 : ℂ))) * t ^ 7 + (((-333354809519 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((580588780151 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((-458140379177 : ℂ) / (92268768248 : ℂ)) * u ^ 2 + ((-3237330365947 : ℂ) / (184537536496 : ℂ)) * u + ((-146734452937 : ℂ) / (369075072992 : ℂ))) * t ^ 6 + (((-27219937527478 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((-12012547133010 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((114131408839235 : ℂ) / (507478225364 : ℂ)) * u ^ 2 + ((7140539969487 : ℂ) / (92268768248 : ℂ)) * u + ((-1257072924917 : ℂ) / (184537536496 : ℂ))) * t ^ 5 + (((-9706385883170 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((-64502159584660 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((-39921550527395 : ℂ) / (253739112682 : ℂ)) * u ^ 2 + ((85691523741781 : ℂ) / (1014956450728 : ℂ)) * u + ((2141112898287 : ℂ) / (184537536496 : ℂ))) * t ^ 4 + (((-19412771766340 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((-7352905816882 : ℂ) / (126869556341 : ℂ)) * u ^ 2 + ((-13344541448399 : ℂ) / (126869556341 : ℂ)) * u + ((-1408532848439 : ℂ) / (22064270668 : ℂ))) * t ^ 3 + (((17471494589706 : ℂ) / (126869556341 : ℂ)) * u ^ 2 + ((39991600770004 : ℂ) / (126869556341 : ℂ)) * u + ((-23013766298301 : ℂ) / (507478225364 : ℂ))) * t ^ 2 + (((27177880472876 : ℂ) / (126869556341 : ℂ)) * u + ((16448116150967 : ℂ) / (126869556341 : ℂ))) * t + (((8735747294853 : ℂ) / (126869556341 : ℂ)))) * hu

lemma QuPoly_deriv_ne_zero {u x : ℂ} (hu : R5_eval u = 0) (hxq : (QuPoly u).eval x = 0) :
    ((-160 : ℂ) * u ^ 5 + (220 : ℂ) * u ^ 3 + (-55 : ℂ) * u) * x ^ 4 + ((-320 : ℂ) * u ^ 4 + (44 : ℂ)) * x ^ 3 + ((288 : ℂ) * u ^ 3 + (-264 : ℂ) * u) * x ^ 2 + ((448 : ℂ) * u ^ 2 + (-88 : ℂ)) * x + ((144 : ℂ) * u) ≠ 0 := by
  intro hd0
  have hbez : ((((-1941285237955 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((-1124021671495 : ℂ) / (92268768248 : ℂ)) * u ^ 3 + ((-1624365732445 : ℂ) / (1014956450728 : ℂ)) * u ^ 2 + ((1480277003475 : ℂ) / (507478225364 : ℂ)) * u + ((1629162706165 : ℂ) / (4059825802912 : ℂ))) * x ^ 3 + (((906498006165 : ℂ) / (11533596031 : ℂ)) * u ^ 4 + ((78296305902813 : ℂ) / (1014956450728 : ℂ)) * u ^ 3 + ((-6368525865665 : ℂ) / (2029912901456 : ℂ)) * u ^ 2 + ((-2833119075019 : ℂ) / (184537536496 : ℂ)) * u + ((-8218340994605 : ℂ) / (4059825802912 : ℂ))) * x ^ 2 + (((-2500984770508 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((-2924434361920 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((98700796915 : ℂ) / (11533596031 : ℂ)) * u ^ 2 + ((3867524065335 : ℂ) / (507478225364 : ℂ)) * u + ((1452067508785 : ℂ) / (2029912901456 : ℂ))) * x + (((-16465556503152 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((-31999635177957 : ℂ) / (253739112682 : ℂ)) * u ^ 3 + ((1529674966035 : ℂ) / (253739112682 : ℂ)) * u ^ 2 + ((18644340496851 : ℂ) / (1014956450728 : ℂ)) * u + ((4431308425597 : ℂ) / (2029912901456 : ℂ)))) * Q5 (x ^ 2) (u * x) 1
      + ((((388257047591 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((224804334299 : ℂ) / (92268768248 : ℂ)) * u ^ 3 + ((324873146489 : ℂ) / (1014956450728 : ℂ)) * u ^ 2 + ((-296055400695 : ℂ) / (507478225364 : ℂ)) * u + ((-325832541233 : ℂ) / (4059825802912 : ℂ))) * x ^ 4 + (((-4910694062559 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((-19250379552053 : ℂ) / (1014956450728 : ℂ)) * u ^ 3 + ((141873009749 : ℂ) / (184537536496 : ℂ)) * u ^ 2 + ((7650705614055 : ℂ) / (2029912901456 : ℂ)) * u + ((2017901635417 : ℂ) / (4059825802912 : ℂ))) * x ^ 3 + (((1067064870107 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((1641567541925 : ℂ) / (507478225364 : ℂ)) * u ^ 3 + ((-3604717448517 : ℂ) / (1014956450728 : ℂ)) * u ^ 2 + ((-3016779821223 : ℂ) / (2029912901456 : ℂ)) * u + ((-11783518536 : ℂ) / (126869556341 : ℂ))) * x ^ 2 + (((8737098806126 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((17015788424585 : ℂ) / (253739112682 : ℂ)) * u ^ 3 + ((-412092316320 : ℂ) / (126869556341 : ℂ)) * u ^ 2 + ((-10758156308689 : ℂ) / (1014956450728 : ℂ)) * u + ((-2663817743713 : ℂ) / (2029912901456 : ℂ))) * x + (((1941277176634 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((4629651144573 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((1614237843139 : ℂ) / (126869556341 : ℂ)) * u ^ 2 + ((-3591771305411 : ℂ) / (507478225364 : ℂ)) * u + ((-1231271012127 : ℂ) / (1014956450728 : ℂ)))) * (((-160 : ℂ) * u ^ 5 + (220 : ℂ) * u ^ 3 + (-55 : ℂ) * u) * x ^ 4 + ((-320 : ℂ) * u ^ 4 + (44 : ℂ)) * x ^ 3 + ((288 : ℂ) * u ^ 3 + (-264 : ℂ) * u) * x ^ 2 + ((448 : ℂ) * u ^ 2 + (-88 : ℂ)) * x + ((144 : ℂ) * u))
      - 1 = R5_eval u * ((((4610514177165 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((143376522489 : ℂ) / (11533596031 : ℂ)) * u ^ 3 + ((-352702904423 : ℂ) / (46134384124 : ℂ)) * u ^ 2 + ((-728859612159 : ℂ) / (184537536496 : ℂ)) * u + ((325832541233 : ℂ) / (369075072992 : ℂ))) * x ^ 7 + (((-333354809519 : ℂ) / (253739112682 : ℂ)) * u ^ 4 + ((580588780151 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((-458140379177 : ℂ) / (92268768248 : ℂ)) * u ^ 2 + ((-3237330365947 : ℂ) / (184537536496 : ℂ)) * u + ((-146734452937 : ℂ) / (369075072992 : ℂ))) * x ^ 6 + (((-27219937527478 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((-12012547133010 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((114131408839235 : ℂ) / (507478225364 : ℂ)) * u ^ 2 + ((7140539969487 : ℂ) / (92268768248 : ℂ)) * u + ((-1257072924917 : ℂ) / (184537536496 : ℂ))) * x ^ 5 + (((-9706385883170 : ℂ) / (126869556341 : ℂ)) * u ^ 4 + ((-64502159584660 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((-39921550527395 : ℂ) / (253739112682 : ℂ)) * u ^ 2 + ((85691523741781 : ℂ) / (1014956450728 : ℂ)) * u + ((2141112898287 : ℂ) / (184537536496 : ℂ))) * x ^ 4 + (((-19412771766340 : ℂ) / (126869556341 : ℂ)) * u ^ 3 + ((-7352905816882 : ℂ) / (126869556341 : ℂ)) * u ^ 2 + ((-13344541448399 : ℂ) / (126869556341 : ℂ)) * u + ((-1408532848439 : ℂ) / (22064270668 : ℂ))) * x ^ 3 + (((17471494589706 : ℂ) / (126869556341 : ℂ)) * u ^ 2 + ((39991600770004 : ℂ) / (126869556341 : ℂ)) * u + ((-23013766298301 : ℂ) / (507478225364 : ℂ))) * x ^ 2 + (((27177880472876 : ℂ) / (126869556341 : ℂ)) * u + ((16448116150967 : ℂ) / (126869556341 : ℂ))) * x + (((8735747294853 : ℂ) / (126869556341 : ℂ)))) := by
    unfold Q5 R5_eval; ring
  have hQ0 : Q5 (x ^ 2) (u * x) 1 = 0 := by rw [← QuPoly_eval]; exact hxq
  rw [hQ0, hd0, hu] at hbez
  norm_num at hbez

/-- Every point of Family A (`25` points on `y = 0`) is an off-axis `A_1` node. -/
theorem familyA_isA1Node {u x : ℂ} (hu : R5_eval u = 0) (hxq : (QuPoly u).eval x = 0) :
    x ≠ 0 ∧ IsA1Node (x, 0, u * x) := by
  have hQ0 : Q5 (x ^ 2) (u * x) 1 = 0 := by rw [← QuPoly_eval]; exact hxq
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hQ0
    unfold Q5 at hQ0
    norm_num at hQ0
  refine ⟨hx0, isA1Node_of_y0 ?_ ?_ ?_ ?_ ?_⟩
  · have hS : S_aff x 0 (u * x) = (x - u * x) * (x ^ 5 * R5_eval u) ^ 2
        + (2 * (u * x) + 1) * (Q5 (x ^ 2) (u * x) 1) ^ 2 := by
      unfold S_aff S11 P11 Re11 T11hom R5_eval Q5; ring
    rw [hS, hu, hQ0]; ring
  · set R5v := x ^ 5 * R5_eval u
    have hR0 : R5v = 0 := by simp [R5v, hu]
    have hSx : Sx x 0 (u * x) = R5v ^ 2
        + 2 * (x - u * x) * R5v * (5 * x ^ 4 + 24 * x ^ 3 * (u * x) - 36 * x ^ 2 * (u * x) ^ 2 - 64 * x * (u * x) ^ 3 + 16 * (u * x) ^ 4)
        + 2 * (2 * (u * x) + 1) * Q5 (x ^ 2) (u * x) 1 * (2 * x * Q5_r (x ^ 2) (u * x)) := by
      unfold Sx Re11_x T11_r Q5_a Q5_r Q5 R5v R5_eval; dsimp only; ring
    rw [hSx, hR0, hQ0]; ring
  · set R5v := x ^ 5 * R5_eval u
    have hR0 : R5v = 0 := by simp [R5v, hu]
    have hSz : Sz x 0 (u * x) = -R5v ^ 2
        + 2 * (x - u * x) * R5v * (6 * x ^ 4 - 24 * x ^ 3 * (u * x) - 96 * x ^ 2 * (u * x) ^ 2 + 64 * x * (u * x) ^ 3 + 160 * (u * x) ^ 4)
        + 2 * (Q5 (x ^ 2) (u * x) 1) ^ 2
        + 2 * (2 * (u * x) + 1) * Q5 (x ^ 2) (u * x) 1 * Q5_z (x ^ 2) (u * x) := by
      unfold Sz T11_z Q5_a Q5_z Q5 R5v R5_eval; dsimp only; ring
    rw [hSz, hR0, hQ0]; ring
  · have hSyy : Syy x 0 (u * x) = x ^ 9 * ((5632 : ℂ) * u ^ 9 + (-11264 : ℂ) * u ^ 7 + (7392 : ℂ) * u ^ 5 + (-1760 : ℂ) * u ^ 3 + (110 : ℂ) * u + (-110 : ℂ))
        + 4 * (2 * (u * x) + 1) * Q5 (x ^ 2) (u * x) 1 * Q5_r (x ^ 2) (u * x) := by
      unfold Syy Re11_yy T11_r Q5_a Q5_r Q5; dsimp only; ring
    rw [hSyy, hQ0, mul_zero, zero_mul, add_zero]
    have hpyy : (5632 : ℂ) * u ^ 9 + (-11264 : ℂ) * u ^ 7 + (7392 : ℂ) * u ^ 5 + (-1760 : ℂ) * u ^ 3 + (110 : ℂ) * u + (-110 : ℂ) ≠ 0 := by
      refine eval_ne_zero_of_bezout hu (A := ((-1 : ℂ) / (121 : ℂ)))
        (B := ((16 : ℂ) / (11 : ℂ)) * u ^ 4 + ((-8 : ℂ) / (11 : ℂ)) * u ^ 3 + ((-12 : ℂ) / (11 : ℂ)) * u ^ 2 + ((4 : ℂ) / (11 : ℂ)) * u + ((1 : ℂ) / (11 : ℂ))) ?_
      unfold R5_eval; ring
    exact mul_ne_zero (pow_ne_zero 9 hx0) hpyy
  · set z0 := u * x
    set R5v := x ^ 5 * R5_eval u
    set R5x := 5 * x ^ 4 + 24 * x ^ 3 * z0 - 36 * x ^ 2 * z0 ^ 2 - 64 * x * z0 ^ 3 + 16 * z0 ^ 4
    set R5z := 6 * x ^ 4 - 24 * x ^ 3 * z0 - 96 * x ^ 2 * z0 ^ 2 + 64 * x * z0 ^ 3 + 160 * z0 ^ 4
    set Q5x := 2 * x * Q5_r (x ^ 2) z0
    set Q5z := Q5_z (x ^ 2) z0
    have hR0 : R5v = 0 := by simp [R5v, hu]
    have hSxx : Sxx x 0 z0 = 2 * (x - z0) * R5x ^ 2 + 2 * (2 * z0 + 1) * Q5x ^ 2 := by
      have hid : Sxx x 0 z0 - (2 * (x - z0) * R5x ^ 2 + 2 * (2 * z0 + 1) * Q5x ^ 2)
          = R5v * (4 * R5x + 2 * (x - z0) * (20 * x ^ 3 + 72 * x ^ 2 * z0 - 72 * x * z0 ^ 2 - 64 * z0 ^ 3))
            + Q5 (x ^ 2) z0 1 * (2 * (2 * z0 + 1) * (2 * Q5_r (x ^ 2) z0 + 4 * x ^ 2 * Q5_rr (x ^ 2) z0)) := by
        dsimp only [R5v, R5x, Q5x, z0]
        unfold Sxx Re11_xx T11_r T11_rr Q5_a Q5_r Q5_rr Q5 R5_eval; dsimp only; ring
      rw [hR0, hQ0] at hid; linear_combination hid
    have hSxz : Sxz x 0 z0 = 2 * (x - z0) * R5x * R5z + 2 * (2 * z0 + 1) * Q5x * Q5z := by
      have hid : Sxz x 0 z0 - (2 * (x - z0) * R5x * R5z + 2 * (2 * z0 + 1) * Q5x * Q5z)
          = R5v * (2 * R5z - 2 * R5x + 2 * (x - z0) * (24 * x ^ 3 - 72 * x ^ 2 * z0 - 192 * x * z0 ^ 2 + 64 * z0 ^ 3))
            + Q5 (x ^ 2) z0 1 * (4 * Q5x + 2 * (2 * z0 + 1) * (2 * x * Q5_rz (x ^ 2) z0)) := by
        dsimp only [R5v, R5x, R5z, Q5x, Q5z, z0]
        unfold Sxz T11_rz Q5_a Q5_r Q5_z Q5_rz Q5 R5_eval; dsimp only; ring
      rw [hR0, hQ0] at hid; linear_combination hid
    have hSzz : Szz x 0 z0 = 2 * (x - z0) * R5z ^ 2 + 2 * (2 * z0 + 1) * Q5z ^ 2 := by
      have hid : Szz x 0 z0 - (2 * (x - z0) * R5z ^ 2 + 2 * (2 * z0 + 1) * Q5z ^ 2)
          = R5v * (-4 * R5z + 2 * (x - z0) * (-24 * x ^ 3 - 192 * x ^ 2 * z0 + 192 * x * z0 ^ 2 + 640 * z0 ^ 3))
            + Q5 (x ^ 2) z0 1 * (8 * Q5z + 2 * (2 * z0 + 1) * Q5_zz (x ^ 2) z0) := by
        dsimp only [R5v, R5z, Q5z, z0]
        unfold Szz T11_zz Q5_a Q5_z Q5_zz Q5 R5_eval; dsimp only; ring
      rw [hR0, hQ0] at hid; linear_combination hid
    have hLag : Sxx x 0 z0 * Szz x 0 z0 - (Sxz x 0 z0) ^ 2
        = 4 * (x - z0) * (2 * z0 + 1) * (R5x * Q5z - R5z * Q5x) ^ 2 := by
      rw [hSxx, hSxz, hSzz]; ring
    rw [hLag]
    have h1mu : 1 - u ≠ 0 := by
      intro h1; have hu1 : u = 1 := by linear_combination -h1
      rw [hu1] at hu; unfold R5_eval at hu; norm_num at hu
    have hxz : x - z0 ≠ 0 := by
      have : x - z0 = x * (1 - u) := by simp [z0]; ring
      rw [this]; exact mul_ne_zero hx0 h1mu
    have h2z1 : 2 * z0 + 1 ≠ 0 := by
      intro hz0
      have hrem : (2 * u) ^ 5 * Q5 (x ^ 2) (u * x) 1 - (-44 * u ^ 3 + 33 * u)
          = (2 * z0 + 1) * (((-512 : ℂ) * u ^ 9 + (704 : ℂ) * u ^ 7 + (-176 : ℂ) * u ^ 5) * x ^ 4 + ((-1024 : ℂ) * u ^ 8 + (-352 : ℂ) * u ^ 6 + (264 : ℂ) * u ^ 4) * x ^ 3 + ((2048 : ℂ) * u ^ 7 + (-1232 : ℂ) * u ^ 5 + (-132 : ℂ) * u ^ 3) * x ^ 2 + ((2560 : ℂ) * u ^ 6 + (-88 : ℂ) * u ^ 4 + (66 : ℂ) * u ^ 2) * x + ((1024 : ℂ) * u ^ 5 + (44 : ℂ) * u ^ 3 + (-33 : ℂ) * u)) := by
        unfold Q5; simp only [z0]; ring
      rw [hQ0, hz0] at hrem
      have hne : -44 * u ^ 3 + 33 * u ≠ 0 := by
        refine eval_ne_zero_of_bezout hu (A := ((8 : ℂ) / (11 : ℂ)) * u ^ 2 + ((4 : ℂ) / (11 : ℂ)) * u + ((-2 : ℂ) / (11 : ℂ)))
          (B := (1 : ℂ)) ?_
        unfold R5_eval; ring
      apply hne; linear_combination -hrem
    have hjac : R5x * Q5z - R5z * Q5x = -x ^ 4 * ((160 : ℂ) * u ^ 4 + (64 : ℂ) * u ^ 3 + (-96 : ℂ) * u ^ 2 + (-24 : ℂ) * u + (6 : ℂ)) * (((-160 : ℂ) * u ^ 5 + (220 : ℂ) * u ^ 3 + (-55 : ℂ) * u) * x ^ 4 + ((-320 : ℂ) * u ^ 4 + (44 : ℂ)) * x ^ 3 + ((288 : ℂ) * u ^ 3 + (-264 : ℂ) * u) * x ^ 2 + ((448 : ℂ) * u ^ 2 + (-88 : ℂ)) * x + ((144 : ℂ) * u)) := by
      have hid : R5x * Q5z - R5z * Q5x
          = 5 * x ^ 4 * R5_eval u * Q5z - x ^ 4 * ((160 : ℂ) * u ^ 4 + (64 : ℂ) * u ^ 3 + (-96 : ℂ) * u ^ 2 + (-24 : ℂ) * u + (6 : ℂ)) * (((-160 : ℂ) * u ^ 5 + (220 : ℂ) * u ^ 3 + (-55 : ℂ) * u) * x ^ 4 + ((-320 : ℂ) * u ^ 4 + (44 : ℂ)) * x ^ 3 + ((288 : ℂ) * u ^ 3 + (-264 : ℂ) * u) * x ^ 2 + ((448 : ℂ) * u ^ 2 + (-88 : ℂ)) * x + ((144 : ℂ) * u)) := by
        unfold R5x R5z Q5x Q5z Q5_r Q5_z R5_eval; simp only [z0]; ring
      rw [hid, hu]; ring
    have hR5p : (160 : ℂ) * u ^ 4 + (64 : ℂ) * u ^ 3 + (-96 : ℂ) * u ^ 2 + (-24 : ℂ) * u + (6 : ℂ) ≠ 0 := by
      refine eval_ne_zero_of_bezout hu (A := ((16 : ℂ) / (11 : ℂ)) * u ^ 4 + ((4 : ℂ) / (11 : ℂ)) * u ^ 3 + ((-14 : ℂ) / (11 : ℂ)) * u ^ 2 + ((-2 : ℂ) / (11 : ℂ)) * u + ((3 : ℂ) / (22 : ℂ)))
        (B := ((-80 : ℂ) / (11 : ℂ)) * u ^ 3 + ((-12 : ℂ) / (11 : ℂ)) * u ^ 2 + ((36 : ℂ) / (11 : ℂ)) * u + ((2 : ℂ) / (11 : ℂ))) ?_
      unfold R5_eval; ring
    have hQup : ((-160 : ℂ) * u ^ 5 + (220 : ℂ) * u ^ 3 + (-55 : ℂ) * u) * x ^ 4 + ((-320 : ℂ) * u ^ 4 + (44 : ℂ)) * x ^ 3 + ((288 : ℂ) * u ^ 3 + (-264 : ℂ) * u) * x ^ 2 + ((448 : ℂ) * u ^ 2 + (-88 : ℂ)) * x + ((144 : ℂ) * u) ≠ 0 := QuPoly_deriv_ne_zero hu hxq
    have hjac_ne : R5x * Q5z - R5z * Q5x ≠ 0 := by
      rw [hjac]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hx0)) hR5p) hQup
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hxz) h2z1) (pow_ne_zero 2 hjac_ne)

/-! ### Family B (`4` orbits on `L_0 : z = -x - 1`, `P_L0(x) = 0`) -/

noncomputable def PL0Poly : Polynomial ℂ :=
  Polynomial.C (25 : ℂ) * Polynomial.X ^ 4 + Polynomial.C (132 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (172 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (88 : ℂ) * Polynomial.X + Polynomial.C (16 : ℂ)

def PL0_eval (x : ℂ) : ℂ :=
  (25 : ℂ) * x ^ 4 + (132 : ℂ) * x ^ 3 + (172 : ℂ) * x ^ 2 + (88 : ℂ) * x + (16 : ℂ)

lemma PL0Poly_eval (x : ℂ) : PL0Poly.eval x = PL0_eval x := by
  unfold PL0Poly PL0_eval
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

lemma PL0Poly_natDegree : PL0Poly.natDegree = 4 := by
  unfold PL0Poly
  compute_degree!

lemma PL0Poly_deriv_eval (x : ℂ) : (Polynomial.derivative PL0Poly).eval x = (100 : ℂ) * x ^ 3 + (396 : ℂ) * x ^ 2 + (344 : ℂ) * x + (88 : ℂ) := by
  unfold PL0Poly
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, zero_mul, add_zero, zero_add]
  ring

theorem PL0Poly_roots_card : PL0Poly.roots.toFinset.card = 4 := by
  refine card_roots_toFinset_of_bezout PL0Poly
    (Polynomial.C ((-47925 : ℂ) / (1364 : ℂ)) * Polynomial.X ^ 2 + Polynomial.C ((-41302 : ℂ) / (341 : ℂ)) * Polynomial.X + Polynomial.C ((-7245 : ℂ) / (124 : ℂ)))
    (Polynomial.C ((47925 : ℂ) / (5456 : ℂ)) * Polynomial.X ^ 3 + Polynomial.C ((228469 : ℂ) / (5456 : ℂ)) * Polynomial.X ^ 2 + Polynomial.C ((106059 : ℂ) / (2728 : ℂ)) * Polynomial.X + Polynomial.C ((29011 : ℂ) / (2728 : ℂ)))
    4 PL0Poly_natDegree ?_
  apply Polynomial.funext
  intro t
  simp only [eval_add, eval_mul, eval_one, PL0Poly_eval, PL0Poly_deriv_eval]
  simp only [eval_pow, eval_C, eval_X]
  unfold PL0_eval
  ring

/-- Every point of Family B (`4` points on `y = 0, z = -x - 1`) is an off-axis `A_1` node. -/
theorem familyB_isA1Node {x : ℂ} (hx : PL0_eval x = 0) :
    x ≠ 0 ∧ IsA1Node (x, 0, -x - 1) := by
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hx; unfold PL0_eval at hx; norm_num at hx
  refine ⟨hx0, isA1Node_of_y0 ?_ ?_ ?_ ?_ ?_⟩
  · have hS : S_aff x 0 (-x - 1) = PL0_eval x * ((0 : ℂ)) := by
      unfold S_aff S11 P11 Re11 T11hom Q5 PL0_eval; ring
    rw [hS, hx, zero_mul]
  · have hSx : Sx x 0 (-x - 1) = PL0_eval x * ((-11 : ℂ) * x ^ 6 + (-330 : ℂ) * x ^ 5 + (-1540 : ℂ) * x ^ 4 + (-2464 : ℂ) * x ^ 3 + (-1584 : ℂ) * x ^ 2 + (-352 : ℂ) * x) := by
      unfold Sx Re11_x T11_r Q5_a Q5_r Q5 PL0_eval; dsimp only; ring
    rw [hSx, hx, zero_mul]
  · have hSz : Sz x 0 (-x - 1) = PL0_eval x * ((-11 : ℂ) * x ^ 6 + (-330 : ℂ) * x ^ 5 + (-1540 : ℂ) * x ^ 4 + (-2464 : ℂ) * x ^ 3 + (-1584 : ℂ) * x ^ 2 + (-352 : ℂ) * x) := by
      unfold Sz T11_z Q5_a Q5_z Q5 PL0_eval; dsimp only; ring
    rw [hSz, hx, zero_mul]
  · have hSyy : Syy x 0 (-x - 1) = (((-112148503579904 : ℂ) / (244140625 : ℂ)) * x ^ 3 + ((-183496168448384 : ℂ) / (244140625 : ℂ)) * x ^ 2 + ((-102923386356736 : ℂ) / (244140625 : ℂ)) * x + ((-19695301322752 : ℂ) / (244140625 : ℂ)))
        + PL0_eval x * (((-396 : ℂ) / (25 : ℂ)) * x ^ 5 + ((-190278 : ℂ) / (625 : ℂ)) * x ^ 4 + ((-25650504 : ℂ) / (15625 : ℂ)) * x ^ 3 + ((-814908072 : ℂ) / (390625 : ℂ)) * x ^ 2 + ((-28970677296 : ℂ) / (9765625 : ℂ)) * x + ((1145018832672 : ℂ) / (244140625 : ℂ))) := by
      unfold Syy Re11_yy T11_r Q5_a Q5_r Q5 PL0_eval; dsimp only; ring
    rw [hSyy, hx, zero_mul, add_zero]
    refine eval_ne_zero_of_bezout hx (A := ((20599175 : ℂ) / (495616 : ℂ)) * x ^ 3 + ((4482327 : ℂ) / (22528 : ℂ)) * x ^ 2 + ((23232347 : ℂ) / (123904 : ℂ)) * x + ((13375 : ℂ) / (256 : ℂ)))
      (B := ((2983169745907243 : ℂ) / (3906250000 : ℂ)) * x ^ 2 + ((6821507258594897 : ℂ) / (7812500000 : ℂ)) * x + ((8232022427869 : ℂ) / (31250000 : ℂ))) ?_
    unfold PL0_eval; ring
  · have hH2d : Sxx x 0 (-x - 1) * Szz x 0 (-x - 1) - (Sxz x 0 (-x - 1)) ^ 2
        = (((5603721559550751751237636784128 : ℂ) / (1490116119384765625 : ℂ)) * x ^ 3 + ((9169289766290172225087083839488 : ℂ) / (1490116119384765625 : ℂ)) * x ^ 2 + ((5143332702736878595276471140352 : ℂ) / (1490116119384765625 : ℂ)) * x + ((984265395497478631546442481664 : ℂ) / (1490116119384765625 : ℂ)))
          + PL0_eval x * ((-302500 : ℂ) * x ^ 14 + (-17612760 : ℂ) * x ^ 13 + ((-8941406804 : ℂ) / (25 : ℂ)) * x ^ 12 + ((-1986052428272 : ℂ) / (625 : ℂ)) * x ^ 11 + ((-240412552330896 : ℂ) / (15625 : ℂ)) * x ^ 10 + ((-17750156300532128 : ℂ) / (390625 : ℂ)) * x ^ 9 + ((-850017028700946304 : ℂ) / (9765625 : ℂ)) * x ^ 8 + ((-27318712143919657472 : ℂ) / (244140625 : ℂ)) * x ^ 7 + ((-598771141976545066496 : ℂ) / (6103515625 : ℂ)) * x ^ 6 + ((-8928252499056445372928 : ℂ) / (152587890625 : ℂ)) * x ^ 5 + ((-90126221253337687880704 : ℂ) / (3814697265625 : ℂ)) * x ^ 4 + ((-489040703926817070876672 : ℂ) / (95367431640625 : ℂ)) * x ^ 3 + ((-9561734000067326622212096 : ℂ) / (2384185791015625 : ℂ)) * x ^ 2 + ((671240771091884695572406272 : ℂ) / (59604644775390625 : ℂ)) * x + ((-61519541320154914471652655104 : ℂ) / (1490116119384765625 : ℂ))) := by
      unfold Sxx Szz Sxz Re11_xx T11_r T11_rr T11_rz T11_zz Q5_a Q5_r Q5_z Q5_rr Q5_rz Q5_zz Q5 PL0_eval
      dsimp only; ring
    rw [hH2d, hx, zero_mul, add_zero]
    refine eval_ne_zero_of_bezout hx (A := ((-399228205528575 : ℂ) / (45774681407488 : ℂ)) * x ^ 3 + ((-14822253635517 : ℂ) / (357614698496 : ℂ)) * x ^ 2 + ((-27273475647745 : ℂ) / (715229396992 : ℂ)) * x + ((-15131176895403 : ℂ) / (1430458793984 : ℂ)))
      (B := ((1025887574297455705895999243494151169 : ℂ) / (781965255737304687500000 : ℂ)) * x ^ 2 + ((9889345669175068876190573511074913 : ℂ) / (6799697875976562500000 : ℂ)) * x + ((170736721979432438673473833762084987 : ℂ) / (390982627868652343750000 : ℂ))) ?_
    unfold PL0_eval; ring

/-- Family A and Family B are disjoint on `y = 0`. -/
theorem familyA_disjoint_familyB {u xA xB : ℂ}
    (hu : R5_eval u = 0) (hxB : PL0_eval xB = 0) :
    (xA, u * xA) ≠ (xB, -xB - 1) := by
  intro heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, hz⟩
  have hrel : (u + 1) * xA = -1 := by linear_combination hz
  have hval : (u + 1) ^ 4 * PL0_eval xA = (16 : ℂ) * u ^ 4 + (-24 : ℂ) * u ^ 3 + (4 : ℂ) * u ^ 2 + (12 : ℂ) * u + (-7 : ℂ) := by
    unfold PL0_eval
    linear_combination
      (25 * (u + 1) ^ 3 * xA ^ 3 - 25 * (u + 1) ^ 2 * xA ^ 2 + 25 * (u + 1) * xA - 25
      + 132 * (u + 1) ^ 3 * xA ^ 2 - 132 * (u + 1) ^ 2 * xA + 132 * (u + 1)
      + 172 * (u + 1) ^ 3 * xA - 172 * (u + 1) ^ 2
      + 88 * (u + 1) ^ 3) * hrel
  rw [hxB, mul_zero] at hval
  have hne : (16 : ℂ) * u ^ 4 + (-24 : ℂ) * u ^ 3 + (4 : ℂ) * u ^ 2 + (12 : ℂ) * u + (-7 : ℂ) ≠ 0 := by
    refine eval_ne_zero_of_bezout hu (A := ((-16 : ℂ) / (23 : ℂ)) * u ^ 4 + ((-64 : ℂ) / (23 : ℂ)) * u ^ 3 + ((-36 : ℂ) / (23 : ℂ)) * u ^ 2 + ((8 : ℂ) / (23 : ℂ)) * u + ((-1 : ℂ) / (23 : ℂ)))
      (B := ((8 : ℂ) / (23 : ℂ)) * u ^ 3 + ((16 : ℂ) / (23 : ℂ)) * u ^ 2 + ((-28 : ℂ) / (23 : ℂ)) * u + ((16 : ℂ) / (23 : ℂ))) ?_
    unfold R5_eval; ring
  exact hne hval.symm

end Undecic430
