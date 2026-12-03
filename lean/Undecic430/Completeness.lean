import Undecic430.Main

/-!
# Global Completeness in `ℙ³(ℂ)`: Exactness of the 430 Ordinary Double Points

This module proves that the projective undecic surface `X_11 = {S11 = 0} ⊂ ℙ³(ℂ)` has
**no other singularities anywhere in `ℙ³(ℂ)`** beyond the 430 ordinary double points
constructed in `Undecic430.Main`:

1. **Homogeneous partial derivatives** `S11_x, S11_y, S11_z, S11_w` linked to `S11` via `HasDerivAt`.
2. **Pure-algebraic complex rotational reduction** (zero polar coordinates):
   `2 * (y * S11_x - x * S11_y) = -11 * I * ((x + I * y)^11 - (x - I * y)^11)`,
   showing that every singular point in `ℂ⁴ \ {0}` lies in the `C_11`-orbit of the
   reflection plane `y = 0` (including complex points and the isotropic cone `x² + y² = 0`).
3. **Smoothness at infinity (`w = 0`)**: explicit univariate `ℚ`-Bézout certificate.
4. **Uniqueness on the `z`-axis (`x = y = 0`)**: explicit univariate `ℚ`-Bézout certificate.
5. **Exact classification on `y = 0, w = 1`**: splitting `S(x, 0, z) = (x + z + 1) * C10(x, z)`,
   classifying all singularities on `L_0` (`x + z + 1 = 0`) and on the residual decic `C10`
   via two exact `ℤ[x, z]` ideal-membership certificates of total degree 20.
-/

namespace Undecic430

open Complex Polynomial

/-! ### 1. Homogeneous partial derivatives of `S11(x, y, z, w)` -/

def Q5_r_hom (r z w : ℂ) : ℂ :=
  -22 * (z - w) * r + 44 * (z ^ 3 - 2 * z * w ^ 2 - w ^ 3)

def Q5_z_hom (r z w : ℂ) : ℂ :=
  -11 * r ^ 2 + 44 * (3 * z ^ 2 - 2 * w ^ 2) * r
    - 16 * (10 * z ^ 4 + 20 * z ^ 3 * w - 18 * z ^ 2 * w ^ 2 - 28 * z * w ^ 3 - 9 * w ^ 4)

def Q5_w_hom (r z w : ℂ) : ℂ :=
  11 * r ^ 2 + 44 * (-4 * z * w - 3 * w ^ 2) * r
    - 16 * (5 * z ^ 4 - 12 * z ^ 3 * w - 42 * z ^ 2 * w ^ 2 - 36 * z * w ^ 3 - 10 * w ^ 4)

def S11_x (x y z w : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2
  Re11_x x y - 2 * x * T11_r r2 z + 4 * x * (2 * z + w) * Q5 r2 z w * Q5_r_hom r2 z w

def S11_y (x y z w : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2
  Re11_y x y - 2 * y * T11_r r2 z + 4 * y * (2 * z + w) * Q5 r2 z w * Q5_r_hom r2 z w

def S11_z (x y z w : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2
  (-T11_z r2 z) + 2 * (Q5 r2 z w) ^ 2 + 2 * (2 * z + w) * Q5 r2 z w * Q5_z_hom r2 z w

def S11_w (x y z w : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2
  (Q5 r2 z w) ^ 2 + 2 * (2 * z + w) * Q5 r2 z w * Q5_w_hom r2 z w

private lemma hd_helper {f : ℂ → ℂ} {x d : ℂ}
    (h : HasDerivAt f d x) {d' : ℂ} (heq : d = d') : HasDerivAt f d' x :=
  heq ▸ h

macro "hderiv_step" : tactic =>
  `(tactic|
    (apply hd_helper
     · repeat' first
         | with_reducible exact hasDerivAt_id' _
         | with_reducible exact hasDerivAt_const _ _
         | with_reducible apply HasDerivAt.fun_add
         | with_reducible apply HasDerivAt.fun_sub
         | with_reducible apply HasDerivAt.fun_neg
         | with_reducible apply HasDerivAt.fun_pow
         | with_reducible apply HasDerivAt.fun_mul
     · ring))

private lemma hd_Q5_r_hom (r z w : ℂ) : HasDerivAt (fun t => Q5 t z w) (Q5_r_hom r z w) r := by
  unfold Q5 Q5_r_hom; hderiv_step

private lemma hd_Q5_z_hom (r z w : ℂ) : HasDerivAt (fun t => Q5 r t w) (Q5_z_hom r z w) z := by
  unfold Q5 Q5_z_hom; hderiv_step

private lemma hd_Q5_w_hom (r z w : ℂ) : HasDerivAt (fun t => Q5 r z t) (Q5_w_hom r z w) w := by
  unfold Q5 Q5_w_hom; hderiv_step

private lemma hd_T11_r_hom (r z : ℂ) : HasDerivAt (fun t => T11hom t z) (T11_r r z) r := by
  unfold T11hom T11_r; hderiv_step

private lemma hd_T11_z_hom (r z : ℂ) : HasDerivAt (fun t => T11hom r t) (T11_z r z) z := by
  unfold T11hom T11_z; hderiv_step

private lemma hd_Re11_x_hom (x y : ℂ) : HasDerivAt (fun t => Re11 t y) (Re11_x x y) x := by
  unfold Re11 Re11_x; hderiv_step

private lemma hd_Re11_y_hom (x y : ℂ) : HasDerivAt (fun t => Re11 x t) (Re11_y x y) y := by
  unfold Re11 Re11_y; hderiv_step

private lemma hd_r2_x_hom (x y : ℂ) : HasDerivAt (fun t => t ^ 2 + y ^ 2) (2 * x) x := by
  hderiv_step

private lemma hd_r2_y_hom (x y : ℂ) : HasDerivAt (fun t => x ^ 2 + t ^ 2) (2 * y) y := by
  hderiv_step

private lemma hd_comp_hom {f g : ℂ → ℂ} {x f' g' : ℂ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun t => f (g t)) (f' * g') x :=
  HasDerivAt.comp x hf hg

theorem hasDerivAt_S11_x (x y z w : ℂ) : HasDerivAt (fun t => S11 t y z w) (S11_x x y z w) x := by
  have hfn : (fun t => S11 t y z w) = fun t => Re11 t y - T11hom (t ^ 2 + y ^ 2) z + (2 * z + w) * (Q5 (t ^ 2 + y ^ 2) z w) ^ 2 := rfl
  rw [hfn]
  have h1 := hd_Re11_x_hom x y
  have h2 := hd_comp_hom (hd_r2_x_hom x y) (hd_T11_r_hom (x ^ 2 + y ^ 2) z)
  have h3 := hd_comp_hom (hd_r2_x_hom x y) (hd_Q5_r_hom (x ^ 2 + y ^ 2) z w)
  have h4 := (hasDerivAt_const x (2 * z + w)).fun_mul (h3.fun_pow 2)
  refine hd_helper ((h1.fun_sub h2).fun_add h4) ?_
  unfold S11_x; dsimp only; ring

theorem hasDerivAt_S11_y (x y z w : ℂ) : HasDerivAt (fun t => S11 x t z w) (S11_y x y z w) y := by
  have hfn : (fun t => S11 x t z w) = fun t => Re11 x t - T11hom (x ^ 2 + t ^ 2) z + (2 * z + w) * (Q5 (x ^ 2 + t ^ 2) z w) ^ 2 := rfl
  rw [hfn]
  have h1 := hd_Re11_y_hom x y
  have h2 := hd_comp_hom (hd_r2_y_hom x y) (hd_T11_r_hom (x ^ 2 + y ^ 2) z)
  have h3 := hd_comp_hom (hd_r2_y_hom x y) (hd_Q5_r_hom (x ^ 2 + y ^ 2) z w)
  have h4 := (hasDerivAt_const y (2 * z + w)).fun_mul (h3.fun_pow 2)
  refine hd_helper ((h1.fun_sub h2).fun_add h4) ?_
  unfold S11_y; dsimp only; ring

theorem hasDerivAt_S11_z (x y z w : ℂ) : HasDerivAt (fun t => S11 x y t w) (S11_z x y z w) z := by
  have hfn : (fun t => S11 x y t w) = fun t => Re11 x y - T11hom (x ^ 2 + y ^ 2) t + (2 * t + w) * (Q5 (x ^ 2 + y ^ 2) t w) ^ 2 := rfl
  rw [hfn]
  have h1 := hasDerivAt_const z (Re11 x y)
  have h2 := hd_T11_z_hom (x ^ 2 + y ^ 2) z
  have hL : HasDerivAt (fun t => 2 * t + w) 2 z := by hderiv_step
  have h3 := hd_Q5_z_hom (x ^ 2 + y ^ 2) z w
  have h4 := hL.fun_mul (h3.fun_pow 2)
  refine hd_helper ((h1.fun_sub h2).fun_add h4) ?_
  unfold S11_z; dsimp only; ring

theorem hasDerivAt_S11_w (x y z w : ℂ) : HasDerivAt (fun t => S11 x y z t) (S11_w x y z w) w := by
  have hfn : (fun t => S11 x y z t) = fun t => Re11 x y - T11hom (x ^ 2 + y ^ 2) z + (2 * z + t) * (Q5 (x ^ 2 + y ^ 2) z t) ^ 2 := rfl
  rw [hfn]
  have h1 := hasDerivAt_const w (Re11 x y - T11hom (x ^ 2 + y ^ 2) z)
  have hL : HasDerivAt (fun t => 2 * z + t) 1 w := by hderiv_step
  have h3 := hd_Q5_w_hom (x ^ 2 + y ^ 2) z w
  have h4 := hL.fun_mul (h3.fun_pow 2)
  refine hd_helper (h1.fun_add h4) ?_
  unfold S11_w; dsimp only; ring

lemma S11_euler (x y z w : ℂ) :
    x * S11_x x y z w + y * S11_y x y z w + z * S11_z x y z w + w * S11_w x y z w
      = 11 * S11 x y z w := by
  unfold S11 S11_x S11_y S11_z S11_w P11 Re11 Re11_x Re11_y T11hom T11_r T11_z
    Q5 Q5_r_hom Q5_z_hom Q5_w_hom
  dsimp only; ring

lemma S11_x_homog (c x y z w : ℂ) : S11_x (c * x) (c * y) (c * z) (c * w) = c ^ 10 * S11_x x y z w := by
  unfold S11_x Re11_x T11_r Q5 Q5_r_hom; dsimp only; ring
lemma S11_y_homog (c x y z w : ℂ) : S11_y (c * x) (c * y) (c * z) (c * w) = c ^ 10 * S11_y x y z w := by
  unfold S11_y Re11_y T11_r Q5 Q5_r_hom; dsimp only; ring
lemma S11_z_homog (c x y z w : ℂ) : S11_z (c * x) (c * y) (c * z) (c * w) = c ^ 10 * S11_z x y z w := by
  unfold S11_z T11_z Q5 Q5_z_hom; dsimp only; ring
lemma S11_w_homog (c x y z w : ℂ) : S11_w (c * x) (c * y) (c * z) (c * w) = c ^ 10 * S11_w x y z w := by
  unfold S11_w Q5 Q5_w_hom; dsimp only; ring

lemma S11_x_w1 (x y z : ℂ) : S11_x x y z 1 = Sx x y z := by
  unfold S11_x Sx Q5_a Q5_r Q5_r_hom Q5; dsimp only; ring
lemma S11_y_w1 (x y z : ℂ) : S11_y x y z 1 = Sy x y z := by
  unfold S11_y Sy Q5_a Q5_r Q5_r_hom Q5; dsimp only; ring
lemma S11_z_w1 (x y z : ℂ) : S11_z x y z 1 = Sz x y z := by
  unfold S11_z Sz Q5_a Q5_z Q5_z_hom Q5; dsimp only; ring

/-- A projective singular point `(x : y : z : w) ∈ ℙ³(ℂ)` of `S11 = 0`. -/
def IsProjSingular (x y z w : ℂ) : Prop :=
  (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
  S11 x y z w = 0 ∧ S11_x x y z w = 0 ∧ S11_y x y z w = 0 ∧
  S11_z x y z w = 0 ∧ S11_w x y z w = 0

lemma isProjSingular_scale {c x y z w : ℂ} (hc : c ≠ 0) (h : IsProjSingular x y z w) :
    IsProjSingular (c * x) (c * y) (c * z) (c * w) := by
  rcases h with ⟨hnz, hS, hx, hy, hz, hw⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hnz with h1 | h2 | h3 | h4
    · exact Or.inl (mul_ne_zero hc h1)
    · exact Or.inr (Or.inl (mul_ne_zero hc h2))
    · exact Or.inr (Or.inr (Or.inl (mul_ne_zero hc h3)))
    · exact Or.inr (Or.inr (Or.inr (mul_ne_zero hc h4)))
  · rw [S11_homog, hS, mul_zero]
  · rw [S11_x_homog, hx, mul_zero]
  · rw [S11_y_homog, hy, mul_zero]
  · rw [S11_z_homog, hz, mul_zero]
  · rw [S11_w_homog, hw, mul_zero]

lemma isProjSingular_of_isA1Node {p : ℂ × ℂ × ℂ} (hp : IsA1Node p) :
    IsProjSingular p.1 p.2.1 p.2.2 1 := by
  rcases p with ⟨x, y, z⟩
  rcases hp with ⟨hS, hSx, hSy, hSz, _⟩
  have hS' : S11 x y z 1 = 0 := hS
  have hx' : S11_x x y z 1 = 0 := by rw [S11_x_w1]; exact hSx
  have hy' : S11_y x y z 1 = 0 := by rw [S11_y_w1]; exact hSy
  have hz' : S11_z x y z 1 = 0 := by rw [S11_z_w1]; exact hSz
  have hw' : S11_w x y z 1 = 0 := by
    have he := S11_euler x y z 1
    rw [hS', hx', hy', hz'] at he
    linear_combination he
  exact ⟨Or.inr (Or.inr (Or.inr one_ne_zero)), hS', hx', hy', hz', hw'⟩

/-! ### 2. Pure-algebraic complex rotational reduction (zero polar coordinates) -/

private lemma I_even_pows12 :
    I ^ 2 = -1 ∧ I ^ 4 = 1 ∧ I ^ 6 = -1 ∧ I ^ 8 = 1 ∧ I ^ 10 = -1 ∧ I ^ 12 = 1 := by
  have h2 : I ^ 2 = -1 := I_sq
  have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  have h6 : I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, h2]; norm_num
  have h8 : I ^ 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, h2]; norm_num
  have h10 : I ^ 10 = -1 := by rw [show (10 : ℕ) = 2 * 5 from rfl, pow_mul, h2]; norm_num
  have h12 : I ^ 12 = 1 := by rw [show (12 : ℕ) = 2 * 6 from rfl, pow_mul, h2]; norm_num
  exact ⟨h2, h4, h6, h8, h10, h12⟩

theorem rot_deriv_S11 (x y z w : ℂ) :
    2 * (y * S11_x x y z w - x * S11_y x y z w)
      = -11 * I * ((x + I * y) ^ 11 - (x - I * y) ^ 11) := by
  obtain ⟨h2, h4, h6, h8, h10, h12⟩ := I_even_pows12
  unfold S11_x S11_y Re11_x Re11_y
  dsimp only
  ring_nf
  simp only [h2, h4, h6, h8, h10, h12]
  ring

private lemma cis11_sq_pow11 (k : Fin 11) : ((c11 k + I * s11 k) ^ 2) ^ 11 = 1 := by
  have h : (c11 k + I * s11 k) ^ 11 = 1 := by
    have he := Complex.exp_mul_I (2 * Real.pi * (k : ℕ) / 11)
    have hc : c11 k + I * s11 k = Complex.exp ((2 * Real.pi * (k : ℕ) / 11 : ℂ) * I) := by
      unfold c11 s11; rw [he]; ring
    rw [hc, ← Complex.exp_nat_mul]
    have harg : (11 : ℕ) * ((2 * Real.pi * (k : ℕ) / 11 : ℂ) * I) = (k : ℕ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  calc ((c11 k + I * s11 k) ^ 2) ^ 11 = ((c11 k + I * s11 k) ^ 11) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [h]
    _ = 1 := one_pow 2

private lemma cis11_sq_injective : Function.Injective (fun k : Fin 11 => (c11 k + I * s11 k) ^ 2) := by
  intro k1 k2 heq
  dsimp only at heq
  have h1 : Complex.exp ((4 * Real.pi * (k1 : ℕ) / 11 : ℂ) * I) = (c11 k1 + I * s11 k1) ^ 2 := by
    unfold c11 s11
    have := Complex.exp_mul_I (2 * Real.pi * (k1 : ℕ) / 11)
    rw [show (4 * Real.pi * (k1 : ℕ) / 11 : ℂ) * I = (2 : ℕ) * ((2 * Real.pi * (k1 : ℕ) / 11 : ℂ) * I) by push_cast; ring]
    rw [Complex.exp_nat_mul, this]; ring
  have h2 : Complex.exp ((4 * Real.pi * (k2 : ℕ) / 11 : ℂ) * I) = (c11 k2 + I * s11 k2) ^ 2 := by
    unfold c11 s11
    have := Complex.exp_mul_I (2 * Real.pi * (k2 : ℕ) / 11)
    rw [show (4 * Real.pi * (k2 : ℕ) / 11 : ℂ) * I = (2 : ℕ) * ((2 * Real.pi * (k2 : ℕ) / 11 : ℂ) * I) by push_cast; ring]
    rw [Complex.exp_nat_mul, this]; ring
  rw [← h1, ← h2, Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨m, hm⟩
  have hmul : ((4 * (k1 : ℤ) - 4 * (k2 : ℤ) - 22 * m : ℤ) : ℂ) * (Real.pi * I / 11) = 0 := by
    push_cast; linear_combination hm
  have hpi_ne : (Real.pi : ℂ) * I / 11 ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ I_ne_zero) (by norm_num)
    exact_mod_cast Real.pi_ne_zero
  have hint0 : ((4 * (k1 : ℤ) - 4 * (k2 : ℤ) - 22 * m : ℤ) : ℂ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hpi_ne
  have hint : 4 * (k1 : ℤ) - 4 * (k2 : ℤ) - 22 * m = 0 := by exact_mod_cast hint0
  have hk1 := k1.isLt
  have hk2 := k2.isLt
  have heq_val : (k1 : ℕ) = (k2 : ℕ) := by omega
  exact Fin.ext heq_val

private lemma pow11_eq_one_iff_cis {ζ : ℂ} (hζ : ζ ^ 11 = 1) :
    ∃ k : Fin 11, ζ = (c11 k + I * s11 k) ^ 2 := by
  let P : Polynomial ℂ := Polynomial.X ^ 11 - Polynomial.C 1
  have hdeg : P.natDegree = 11 := by
    unfold P; compute_degree!
  have hne0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; norm_num at hdeg
  let S : Finset ℂ := Finset.univ.image (fun k : Fin 11 => (c11 k + I * s11 k) ^ 2)
  have hcardS : S.card = 11 := by
    rw [Finset.card_image_of_injective _ cis11_sq_injective, Finset.card_univ, Fintype.card_fin]
  have hsub : S ⊆ P.roots.toFinset := by
    intro w hw
    rw [Finset.mem_image] at hw
    rcases hw with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot.def]
    unfold P
    simp only [eval_sub, eval_pow, eval_X, eval_C, cis11_sq_pow11, sub_self]
  have hle : P.roots.toFinset.card ≤ 11 := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = 11 := hdeg
  have heq_set : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : ζ ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot.def]
    unfold P
    simp only [eval_sub, eval_pow, eval_X, eval_C, hζ, sub_self]
  rw [← heq_set, Finset.mem_image] at hmem
  rcases hmem with ⟨k, _, hk⟩
  exact ⟨k, hk.symm⟩

theorem exists_rot11_y0_of_grad {x y z w : ℂ}
    (hx : S11_x x y z w = 0) (hy : S11_y x y z w = 0) :
    ∃ k : Fin 11, s11 k * x + c11 k * y = 0 := by
  have hrot := rot_deriv_S11 x y z w
  rw [hx, hy] at hrot
  have hpow : (x + I * y) ^ 11 = (x - I * y) ^ 11 := by
    have h0 : -11 * I * ((x + I * y) ^ 11 - (x - I * y) ^ 11) = 0 := by linear_combination -hrot
    have hcoeff : (-11 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
    have hdiff := (mul_eq_zero.mp h0).resolve_left hcoeff
    linear_combination hdiff
  by_cases hxy : x + I * y = 0
  · have hm : (x - I * y) ^ 11 = 0 := by rw [← hpow, hxy]; norm_num
    have hm0 : x - I * y = 0 := eq_zero_of_pow_eq_zero hm
    have hx0 : x = 0 := by linear_combination (hxy + hm0) / 2
    have hy0 : y = 0 := by
      have : I * y = 0 := by linear_combination (hxy - hm0) / 2
      exact (mul_eq_zero.mp this).resolve_left I_ne_zero
    exact ⟨0, by rw [hx0, hy0]; ring⟩
  · have hζ11 : ((x - I * y) / (x + I * y)) ^ 11 = 1 := by
      rw [div_pow, ← hpow, div_self (pow_ne_zero 11 hxy)]
    obtain ⟨k, hk⟩ := pow11_eq_one_iff_cis hζ11
    refine ⟨k, ?_⟩
    have hcs := c11_sq_add_s11_sq k
    have hmul : x - I * y = (c11 k + I * s11 k) ^ 2 * (x + I * y) := by
      rw [← hk, div_mul_cancel₀ _ hxy]
    have hprod : (c11 k - I * s11 k) * (x - I * y) = (c11 k + I * s11 k) * (x + I * y) := by
      rw [hmul]
      have h1 : (c11 k - I * s11 k) * (c11 k + I * s11 k) = 1 := by
        linear_combination hcs - s11 k ^ 2 * I_sq
      linear_combination (c11 k + I * s11 k) * (x + I * y) * h1
    have h2I : 2 * I * (s11 k * x + c11 k * y) = 0 := by
      linear_combination -hprod
    exact (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)

lemma isProjSingular_rot (k : Fin 11) {x y z w : ℂ} (h : IsProjSingular x y z w) :
    IsProjSingular (c11 k * x - s11 k * y) (s11 k * x + c11 k * y) z w := by
  set u := c11 k * x - s11 k * y
  set v := s11 k * x + c11 k * y
  rcases h with ⟨hnz, hS, hSx, hSy, hSz, hSw⟩
  have hr : u ^ 2 + v ^ 2 = x ^ 2 + y ^ 2 := by
    have hcs := c11_sq_add_s11_sq k
    linear_combination (x ^ 2 + y ^ 2) * hcs
  have hcs := c11_sq_add_s11_sq k
  have hRe : Re11 u v = Re11 x y := by
    have h1 := S_aff_rot k x y z
    unfold S_aff S11 P11 at h1
    have hr' := r2_rot k x y
    rw [hr'] at h1
    linear_combination h1
  have hS' : S11 u v z w = 0 := by
    have hS_eq : S11 u v z w = S11 x y z w := by
      unfold S11 P11; rw [hr]; linear_combination hRe
    rw [hS_eq, hS]
  have hRe_d := Re11_derivs_rot k x y
  have hgx : c11 k * S11_x u v z w + s11 k * S11_y u v z w = S11_x x y z w := by
    unfold S11_x S11_y; dsimp only; rw [hr]
    linear_combination hRe_d.1 + (-2 * x * T11_r (x ^ 2 + y ^ 2) z
      + 4 * x * (2 * z + w) * Q5 (x ^ 2 + y ^ 2) z w * Q5_r_hom (x ^ 2 + y ^ 2) z w) * hcs
  have hgy : -s11 k * S11_x u v z w + c11 k * S11_y u v z w = S11_y x y z w := by
    unfold S11_x S11_y; dsimp only; rw [hr]
    linear_combination hRe_d.2 + (-2 * y * T11_r (x ^ 2 + y ^ 2) z
      + 4 * y * (2 * z + w) * Q5 (x ^ 2 + y ^ 2) z w * Q5_r_hom (x ^ 2 + y ^ 2) z w) * hcs
  have hSx' : S11_x u v z w = 0 := by
    linear_combination c11 k * hgx - s11 k * hgy + c11 k * hSx - s11 k * hSy - S11_x u v z w * hcs
  have hSy' : S11_y u v z w = 0 := by
    linear_combination s11 k * hgx + c11 k * hgy + s11 k * hSx + c11 k * hSy - S11_y u v z w * hcs
  have hSz' : S11_z u v z w = 0 := by
    have : S11_z u v z w = S11_z x y z w := by unfold S11_z; dsimp only; rw [hr]
    rw [this, hSz]
  have hSw' : S11_w u v z w = 0 := by
    have : S11_w u v z w = S11_w x y z w := by unfold S11_w; dsimp only; rw [hr]
    rw [this, hSw]
  have hnz' : u ≠ 0 ∨ v ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hu0, hv0, hz0, hw0⟩
    have hx0 : x = 0 := by linear_combination c11 k * hu0 + s11 k * hv0 - x * hcs
    have hy0 : y = 0 := by linear_combination -s11 k * hu0 + c11 k * hv0 - y * hcs
    rcases hnz with h1 | h2 | h3 | h4
    · exact h1 hx0
    · exact h2 hy0
    · exact h3 hz0
    · exact h4 hw0
  exact ⟨hnz', hS', hSx', hSy', hSz', hSw'⟩

/-! ### 3. Smoothness at infinity (`w = 0`, `y = 0`) and uniqueness on the `z`-axis -/

theorem not_projSingular_w0_y0 (x z : ℂ) : ¬ IsProjSingular x 0 z 0 := by
  rintro ⟨hnz, hS, _, _, hSz, _⟩
  by_cases hx0 : x = 0
  · rw [hx0] at hS hnz
    have h0 : (1024 : ℂ) * z ^ 11 = 0 := by
      unfold S11 P11 Re11 T11hom Q5 at hS
      linear_combination hS
    have hz0 : z = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (by norm_num))
    rcases hnz with h1 | h2 | h3 | h4
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 hz0
    · exact h4 rfl
  · set t := z / x
    have hz_eq : z = x * t := (mul_div_cancel₀ z hx0).symm
    have hS1 : S11 1 0 t 0 = 0 := by
      have hh := S11_homog x 1 0 t 0
      simp only [mul_one, mul_zero, ← hz_eq] at hh
      rw [hS] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero 11 hx0)
    have hSz1 : S11_z 1 0 t 0 = 0 := by
      have hh := S11_z_homog x 1 0 t 0
      simp only [mul_one, mul_zero, ← hz_eq] at hh
      rw [hSz] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero 10 hx0)
    have hbez : (((-65513476608 : ℂ) / (461175625 : ℂ)) * t ^ 9 + ((24030219008 : ℂ) / (461175625 : ℂ)) * t ^ 8 + ((28548232192 : ℂ) / (92235125 : ℂ)) * t ^ 7 + ((-9736529792 : ℂ) / (92235125 : ℂ)) * t ^ 6 + ((-91057934096 : ℂ) / (461175625 : ℂ)) * t ^ 5 + ((26231987896 : ℂ) / (461175625 : ℂ)) * t ^ 4 + ((15659267244 : ℂ) / (461175625 : ℂ)) * t ^ 3 + ((-2310656694 : ℂ) / (461175625 : ℂ)) * t ^ 2 + ((-84105008 : ℂ) / (461175625 : ℂ)) * t + ((-42435092 : ℂ) / (461175625 : ℂ))) * S11 1 0 t 0 + (((65513476608 : ℂ) / (5072931875 : ℂ)) * t ^ 10 + ((-24030219008 : ℂ) / (5072931875 : ℂ)) * t ^ 9 + ((-175497899264 : ℂ) / (5072931875 : ℂ)) * t ^ 8 + ((60697758464 : ℂ) / (5072931875 : ℂ)) * t ^ 7 + ((146050145424 : ℂ) / (5072931875 : ℂ)) * t ^ 6 + ((-44565757624 : ℂ) / (5072931875 : ℂ)) * t ^ 5 + ((-36763072844 : ℂ) / (5072931875 : ℂ)) * t ^ 4 + ((7386182294 : ℂ) / (5072931875 : ℂ)) * t ^ 3 + ((42829496 : ℂ) / (1014586375 : ℂ)) * t ^ 2 + ((110178204 : ℂ) / (1014586375 : ℂ)) * t + ((503610717 : ℂ) / (5072931875 : ℂ))) * S11_z 1 0 t 0 = 1 := by
      unfold S11 S11_z P11 Re11 T11hom T11_z Q5 Q5_z_hom; dsimp only; ring
    rw [hS1, hSz1, mul_zero, mul_zero, add_zero] at hbez
    exact zero_ne_one hbez

theorem zaxis_singular_eq {z : ℂ} (hS : S_aff 0 0 z = 0) (hSz : Sz 0 0 z = 0) : z = -1 := by
  have hS_fac : S_aff 0 0 z = 256 * (z + 1) ^ 2 * ((4 : ℂ) * z ^ 9 + (36 : ℂ) * z ^ 8 + (-54 : ℂ) * z ^ 7 + (-159 : ℂ) * z ^ 6 + (-24 : ℂ) * z ^ 5 + (207 : ℂ) * z ^ 4 + (248 : ℂ) * z ^ 3 + (133 : ℂ) * z ^ 2 + (36 : ℂ) * z + (4 : ℂ)) := by
    unfold S_aff S11 P11 Re11 T11hom Q5; ring
  have hSz_fac : Sz 0 0 z = 256 * (z + 1) * ((44 : ℂ) * z ^ 9 + (396 : ℂ) * z ^ 8 + (-198 : ℂ) * z ^ 7 + (-1650 : ℂ) * z ^ 6 + (-1122 : ℂ) * z ^ 5 + (1122 : ℂ) * z ^ 4 + (2068 : ℂ) * z ^ 3 + (1276 : ℂ) * z ^ 2 + (374 : ℂ) * z + (44 : ℂ)) := by
    unfold Sz T11_z Q5_a Q5_z Q5; dsimp only; ring
  by_contra hne
  have hz1 : z + 1 ≠ 0 := fun h => hne (by linear_combination h)
  have hG0 : ((4 : ℂ) * z ^ 9 + (36 : ℂ) * z ^ 8 + (-54 : ℂ) * z ^ 7 + (-159 : ℂ) * z ^ 6 + (-24 : ℂ) * z ^ 5 + (207 : ℂ) * z ^ 4 + (248 : ℂ) * z ^ 3 + (133 : ℂ) * z ^ 2 + (36 : ℂ) * z + (4 : ℂ)) = 0 := by
    rw [hS_fac] at hS
    exact (mul_eq_zero.mp hS).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz1))
  have hH0 : ((44 : ℂ) * z ^ 9 + (396 : ℂ) * z ^ 8 + (-198 : ℂ) * z ^ 7 + (-1650 : ℂ) * z ^ 6 + (-1122 : ℂ) * z ^ 5 + (1122 : ℂ) * z ^ 4 + (2068 : ℂ) * z ^ 3 + (1276 : ℂ) * z ^ 2 + (374 : ℂ) * z + (44 : ℂ)) = 0 := by
    rw [hSz_fac] at hSz
    exact (mul_eq_zero.mp hSz).resolve_left (mul_ne_zero (by norm_num) hz1)
  have hbez : (((2068781909 : ℂ) / (397312 : ℂ)) * z ^ 8 + ((17681312651 : ℂ) / (397312 : ℂ)) * z ^ 7 + ((-34668591769 : ℂ) / (794624 : ℂ)) * z ^ 6 + ((-139606410317 : ℂ) / (794624 : ℂ)) * z ^ 5 + ((-41943756493 : ℂ) / (794624 : ℂ)) * z ^ 4 + ((125034117649 : ℂ) / (794624 : ℂ)) * z ^ 3 + ((34405772155 : ℂ) / (198656 : ℂ)) * z ^ 2 + ((28536454981 : ℂ) / (397312 : ℂ)) * z + ((9005077761 : ℂ) / (794624 : ℂ))) * ((4 : ℂ) * z ^ 9 + (36 : ℂ) * z ^ 8 + (-54 : ℂ) * z ^ 7 + (-159 : ℂ) * z ^ 6 + (-24 : ℂ) * z ^ 5 + (207 : ℂ) * z ^ 4 + (248 : ℂ) * z ^ 3 + (133 : ℂ) * z ^ 2 + (36 : ℂ) * z + (4 : ℂ)) + (((-2068781909 : ℂ) / (4370432 : ℂ)) * z ^ 8 + ((-17681312651 : ℂ) / (4370432 : ℂ)) * z ^ 7 + ((71906666131 : ℂ) / (8740864 : ℂ)) * z ^ 6 + ((264073774735 : ℂ) / (17481728 : ℂ)) * z ^ 5 + ((-35493115775 : ℂ) / (8740864 : ℂ)) * z ^ 4 + ((-396763199759 : ℂ) / (17481728 : ℂ)) * z ^ 3 + ((-166150951729 : ℂ) / (8740864 : ℂ)) * z ^ 2 + ((-11195843167 : ℂ) / (1589248 : ℂ)) * z + ((-9004879105 : ℂ) / (8740864 : ℂ))) * ((44 : ℂ) * z ^ 9 + (396 : ℂ) * z ^ 8 + (-198 : ℂ) * z ^ 7 + (-1650 : ℂ) * z ^ 6 + (-1122 : ℂ) * z ^ 5 + (1122 : ℂ) * z ^ 4 + (2068 : ℂ) * z ^ 3 + (1276 : ℂ) * z ^ 2 + (374 : ℂ) * z + (44 : ℂ)) = 1 := by ring
  rw [hG0, hH0, mul_zero, mul_zero, add_zero] at hbez
  exact zero_ne_one hbez

/-! ### 4. Residual decic `C10(x, z)` and exact `ℤ[x, z]` ideal-membership certificates -/

private def R5_hom (x z : ℂ) : ℂ :=
  x ^ 5 + 6 * x ^ 4 * z - 12 * x ^ 3 * z ^ 2 - 32 * x ^ 2 * z ^ 3 + 16 * x * z ^ 4 + 32 * z ^ 5

private def Zext_num (x : ℂ) : ℂ :=
  (64723 : ℂ) * x ^ 9 + (-29132 : ℂ) * x ^ 8 + (303228 : ℂ) * x ^ 7 + (11223208 : ℂ) * x ^ 6 + (2366448 : ℂ) * x ^ 5 + (49142496 : ℂ) * x ^ 4 + (373747840 : ℂ) * x ^ 3 + (-131378944 : ℂ) * x ^ 2 + (-124768000 : ℂ) * x + (-35000320 : ℂ)

private lemma Zext_eval_eq (x : ℂ) : (183716864 : ℂ) * Zext_eval x = Zext_num x := by
  unfold Zext_eval Zext_num; ring

private def C10_0 (x : ℂ) : ℂ := x ^ 10 + (-x ^ 9) + x ^ 8 + (120 : ℂ) * x ^ 7 + (-120 : ℂ) * x ^ 6 + (-848 : ℂ) * x ^ 5 + (848 : ℂ) * x ^ 4 + (1792 : ℂ) * x ^ 3 + (-1792 : ℂ) * x ^ 2 + (-1024 : ℂ) * x + (1024 : ℂ)
private def C10_1 (x : ℂ) : ℂ := (10 : ℂ) * x ^ 9 + (-9 : ℂ) * x ^ 8 + (8 : ℂ) * x ^ 7 + (-128 : ℂ) * x ^ 6 + (-2656 : ℂ) * x ^ 5 + (3504 : ℂ) * x ^ 4 + (11136 : ℂ) * x ^ 3 + (-12928 : ℂ) * x ^ 2 + (-9216 : ℂ) * x + (10240 : ℂ)
private def C10_2 (x : ℂ) : ℂ := (-10 : ℂ) * x ^ 8 + (-344 : ℂ) * x ^ 7 + (336 : ℂ) * x ^ 6 + (-208 : ℂ) * x ^ 5 + (2864 : ℂ) * x ^ 4 + (23552 : ℂ) * x ^ 3 + (-34688 : ℂ) * x ^ 2 + (-34048 : ℂ) * x + (43264 : ℂ)
private def C10_3 (x : ℂ) : ℂ := (32 : ℂ) * x ^ 7 + (312 : ℂ) * x ^ 6 + (4192 : ℂ) * x ^ 5 + (-3984 : ℂ) * x ^ 4 + (13440 : ℂ) * x ^ 3 + (-36992 : ℂ) * x ^ 2 + (-63488 : ℂ) * x + (97536 : ℂ)
private def C10_4 (x : ℂ) : ℂ := (-32 : ℂ) * x ^ 6 + (688 : ℂ) * x ^ 5 + (-4880 : ℂ) * x ^ 4 + (-16128 : ℂ) * x ^ 3 + (2688 : ℂ) * x ^ 2 + (-52992 : ℂ) * x + (116480 : ℂ)
private def C10_5 (x : ℂ) : ℂ := (-672 : ℂ) * x ^ 5 + (-16 : ℂ) * x ^ 4 + (-17280 : ℂ) * x ^ 3 + (33408 : ℂ) * x ^ 2 + (6144 : ℂ) * x + (46848 : ℂ)
private def C10_6 (x : ℂ) : ℂ := (672 : ℂ) * x ^ 4 + (4096 : ℂ) * x ^ 3 + (13184 : ℂ) * x ^ 2 + (40704 : ℂ) * x + (-46848 : ℂ)
private def C10_7 (x : ℂ) : ℂ := (1792 : ℂ) * x ^ 3 + (-5888 : ℂ) * x ^ 2 + (13824 : ℂ) * x + (-54528 : ℂ)
private def C10_8 (x : ℂ) : ℂ := (-1792 : ℂ) * x ^ 2 + (-9216 : ℂ) * x + (-4608 : ℂ)
private def C10_9 (x : ℂ) : ℂ := (-1024 : ℂ) * x + (10240 : ℂ)
private def C10_10 (_x : ℂ) : ℂ := (1024 : ℂ)
private def C10 (x z : ℂ) : ℂ := C10_10 x * z ^ 10 + C10_9 x * z ^ 9 + C10_8 x * z ^ 8 + C10_7 x * z ^ 7 + C10_6 x * z ^ 6 + C10_5 x * z ^ 5 + C10_4 x * z ^ 4 + C10_3 x * z ^ 3 + C10_2 x * z ^ 2 + C10_1 x * z + C10_0 x

private def C10x_0 (x : ℂ) : ℂ := (10 : ℂ) * x ^ 9 + (-9 : ℂ) * x ^ 8 + (8 : ℂ) * x ^ 7 + (840 : ℂ) * x ^ 6 + (-720 : ℂ) * x ^ 5 + (-4240 : ℂ) * x ^ 4 + (3392 : ℂ) * x ^ 3 + (5376 : ℂ) * x ^ 2 + (-3584 : ℂ) * x + (-1024 : ℂ)
private def C10x_1 (x : ℂ) : ℂ := (90 : ℂ) * x ^ 8 + (-72 : ℂ) * x ^ 7 + (56 : ℂ) * x ^ 6 + (-768 : ℂ) * x ^ 5 + (-13280 : ℂ) * x ^ 4 + (14016 : ℂ) * x ^ 3 + (33408 : ℂ) * x ^ 2 + (-25856 : ℂ) * x + (-9216 : ℂ)
private def C10x_2 (x : ℂ) : ℂ := (-80 : ℂ) * x ^ 7 + (-2408 : ℂ) * x ^ 6 + (2016 : ℂ) * x ^ 5 + (-1040 : ℂ) * x ^ 4 + (11456 : ℂ) * x ^ 3 + (70656 : ℂ) * x ^ 2 + (-69376 : ℂ) * x + (-34048 : ℂ)
private def C10x_3 (x : ℂ) : ℂ := (224 : ℂ) * x ^ 6 + (1872 : ℂ) * x ^ 5 + (20960 : ℂ) * x ^ 4 + (-15936 : ℂ) * x ^ 3 + (40320 : ℂ) * x ^ 2 + (-73984 : ℂ) * x + (-63488 : ℂ)
private def C10x_4 (x : ℂ) : ℂ := (-192 : ℂ) * x ^ 5 + (3440 : ℂ) * x ^ 4 + (-19520 : ℂ) * x ^ 3 + (-48384 : ℂ) * x ^ 2 + (5376 : ℂ) * x + (-52992 : ℂ)
private def C10x_5 (x : ℂ) : ℂ := (-3360 : ℂ) * x ^ 4 + (-64 : ℂ) * x ^ 3 + (-51840 : ℂ) * x ^ 2 + (66816 : ℂ) * x + (6144 : ℂ)
private def C10x_6 (x : ℂ) : ℂ := (2688 : ℂ) * x ^ 3 + (12288 : ℂ) * x ^ 2 + (26368 : ℂ) * x + (40704 : ℂ)
private def C10x_7 (x : ℂ) : ℂ := (5376 : ℂ) * x ^ 2 + (-11776 : ℂ) * x + (13824 : ℂ)
private def C10x_8 (x : ℂ) : ℂ := (-3584 : ℂ) * x + (-9216 : ℂ)
private def C10x_9 (_x : ℂ) : ℂ := (-1024 : ℂ)
private def C10x (x z : ℂ) : ℂ := C10x_9 x * z ^ 9 + C10x_8 x * z ^ 8 + C10x_7 x * z ^ 7 + C10x_6 x * z ^ 6 + C10x_5 x * z ^ 5 + C10x_4 x * z ^ 4 + C10x_3 x * z ^ 3 + C10x_2 x * z ^ 2 + C10x_1 x * z + C10x_0 x

private def C10z_0 (x : ℂ) : ℂ := (10 : ℂ) * x ^ 9 + (-9 : ℂ) * x ^ 8 + (8 : ℂ) * x ^ 7 + (-128 : ℂ) * x ^ 6 + (-2656 : ℂ) * x ^ 5 + (3504 : ℂ) * x ^ 4 + (11136 : ℂ) * x ^ 3 + (-12928 : ℂ) * x ^ 2 + (-9216 : ℂ) * x + (10240 : ℂ)
private def C10z_1 (x : ℂ) : ℂ := (-20 : ℂ) * x ^ 8 + (-688 : ℂ) * x ^ 7 + (672 : ℂ) * x ^ 6 + (-416 : ℂ) * x ^ 5 + (5728 : ℂ) * x ^ 4 + (47104 : ℂ) * x ^ 3 + (-69376 : ℂ) * x ^ 2 + (-68096 : ℂ) * x + (86528 : ℂ)
private def C10z_2 (x : ℂ) : ℂ := (96 : ℂ) * x ^ 7 + (936 : ℂ) * x ^ 6 + (12576 : ℂ) * x ^ 5 + (-11952 : ℂ) * x ^ 4 + (40320 : ℂ) * x ^ 3 + (-110976 : ℂ) * x ^ 2 + (-190464 : ℂ) * x + (292608 : ℂ)
private def C10z_3 (x : ℂ) : ℂ := (-128 : ℂ) * x ^ 6 + (2752 : ℂ) * x ^ 5 + (-19520 : ℂ) * x ^ 4 + (-64512 : ℂ) * x ^ 3 + (10752 : ℂ) * x ^ 2 + (-211968 : ℂ) * x + (465920 : ℂ)
private def C10z_4 (x : ℂ) : ℂ := (-3360 : ℂ) * x ^ 5 + (-80 : ℂ) * x ^ 4 + (-86400 : ℂ) * x ^ 3 + (167040 : ℂ) * x ^ 2 + (30720 : ℂ) * x + (234240 : ℂ)
private def C10z_5 (x : ℂ) : ℂ := (4032 : ℂ) * x ^ 4 + (24576 : ℂ) * x ^ 3 + (79104 : ℂ) * x ^ 2 + (244224 : ℂ) * x + (-281088 : ℂ)
private def C10z_6 (x : ℂ) : ℂ := (12544 : ℂ) * x ^ 3 + (-41216 : ℂ) * x ^ 2 + (96768 : ℂ) * x + (-381696 : ℂ)
private def C10z_7 (x : ℂ) : ℂ := (-14336 : ℂ) * x ^ 2 + (-73728 : ℂ) * x + (-36864 : ℂ)
private def C10z_8 (x : ℂ) : ℂ := (-9216 : ℂ) * x + (92160 : ℂ)
private def C10z_9 (_x : ℂ) : ℂ := (10240 : ℂ)
private def C10z (x z : ℂ) : ℂ := C10z_9 x * z ^ 9 + C10z_8 x * z ^ 8 + C10z_7 x * z ^ 7 + C10z_6 x * z ^ 6 + C10z_5 x * z ^ 5 + C10z_4 x * z ^ 4 + C10z_3 x * z ^ 3 + C10z_2 x * z ^ 2 + C10z_1 x * z + C10z_0 x

private def C10_x (x z : ℂ) : ℂ := C10x x z
private def C10_z (x z : ℂ) : ℂ := C10z x z

private lemma S_y0_eq_L0_mul_C10 (x z : ℂ) : S_aff x 0 z = (x + z + 1) * C10 x z := by
  unfold S_aff S11 P11 Re11 T11hom Q5 C10 C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10_10
  ring

private lemma Sx_y0_eq_L0_C10 (x z : ℂ) : Sx x 0 z = C10 x z + (x + z + 1) * C10_x x z := by
  unfold Sx Re11_x T11_r Q5_a Q5_r Q5 C10 C10_x C10x C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10_10 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9
  dsimp only; ring

private lemma Sz_y0_eq_L0_C10 (x z : ℂ) : Sz x 0 z = C10 x z + (x + z + 1) * C10_z x z := by
  unfold Sz T11_z Q5_a Q5_z Q5 C10 C10_z C10z C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10_10 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9
  dsimp only; ring

private def cert1_a_0 (x : ℂ) : ℂ := (118548294214238849608235681730 : ℂ) * x ^ 8 + (78035344245155904439311853423 : ℂ) * x ^ 7 + (746418571257857263725925876302 : ℂ) * x ^ 6 + (10541426632843877602332804429312 : ℂ) * x ^ 5 + (-23275347239789294757522424539080 : ℂ) * x ^ 4 + (-68086972381913719466001285874656 : ℂ) * x ^ 3 + (88050477420114950489071637464704 : ℂ) * x ^ 2 + (94148012139824135174005018750976 : ℂ) * x + (-91725948414602376158555615409664 : ℂ)
private def cert1_a_1 (x : ℂ) : ℂ := (112241341764185965220365137220 : ℂ) * x ^ 8 + (914853499356956461195026530102 : ℂ) * x ^ 7 + (991823380806652169263879282373 : ℂ) * x ^ 6 + (-3616581839725056249903677381858 : ℂ) * x ^ 5 + (-69247858854835906153100683550028 : ℂ) * x ^ 4 + (-267740976551098877471636848477752 : ℂ) * x ^ 3 + (478368182655642773604822081352928 : ℂ) * x ^ 2 + (753926999347683350248031678529216 : ℂ) * x + (-824606509197872838158796260487168 : ℂ)
private def cert1_a_2 (x : ℂ) : ℂ := (816226927233854399672917625350 : ℂ) * x ^ 7 + (-3724722970399528352384145218747 : ℂ) * x ^ 6 + (-68252424385200910081525077110458 : ℂ) * x ^ 5 + (21999427122296128631193189911260 : ℂ) * x ^ 4 + (-47479975941658737976432692977840 : ℂ) * x ^ 3 + (689310499163482835319085553231968 : ℂ) * x ^ 2 + (2159551212200336269969303928618592 : ℂ) * x + (-2968936324267766934314057347254016 : ℂ)
private def cert1_a_3 (x : ℂ) : ℂ := (-2953255398056434383389379577890 : ℂ) * x ^ 6 + (-12128232303984977475488818257874 : ℂ) * x ^ 5 + (135719015004444515963049239044620 : ℂ) * x ^ 4 + (841473555205573026547175197650136 : ℂ) * x ^ 3 + (-387914136598212071675242107809600 : ℂ) * x ^ 2 + (1997772410979591627101552768528384 : ℂ) * x + (-5043595188913013137198878341839424 : ℂ)
private def cert1_a_4 (x : ℂ) : ℂ := (62061094825566627012181199054308 : ℂ) * x ^ 5 + (-30323371948256522432042628378716 : ℂ) * x ^ 4 + (487956232345725117711377916696960 : ℂ) * x ^ 3 + (-1382408108371410892845364246655968 : ℂ) * x ^ 2 + (-1741745919497683516425618830932512 : ℂ) * x + (-2761189280065265324059093533805184 : ℂ)
private def cert1_a_5 (x : ℂ) : ℂ := (-26387531897432310908753709858880 : ℂ) * x ^ 5 + (-10665787096700384115484699346384 : ℂ) * x ^ 4 + (-750756093143568945795083014839192 : ℂ) * x ^ 3 + (-136527334375334738202480337582720 : ℂ) * x ^ 2 + (-3698402908527527758850223335728704 : ℂ) * x + (3180587415982754144420981417476736 : ℂ)
private def cert1_a_6 (x : ℂ) : ℂ := (22592934568226057606973876608640 : ℂ) * x ^ 4 + (-86976251265190700884913235611056 : ℂ) * x ^ 3 + (778478002139445372552775933376000 : ℂ) * x ^ 2 + (64769749797470103715007225900064 : ℂ) * x + (4322477144987782652782386119073984 : ℂ)
private def cert1_a_7 (x : ℂ) : ℂ := (123668165389448925357589874534400 : ℂ) * x ^ 3 + (-114436146916004832736617640260576 : ℂ) * x ^ 2 + (1860985841781990069334378217163456 : ℂ) * x + (-283285335622379388173518273250048 : ℂ)
private def cert1_a_8 (x : ℂ) : ℂ := (-59691114154204934804698367475840 : ℂ) * x ^ 2 + (-269137493122938361311334686355968 : ℂ) * x + (-1570559655632781659048901532559360 : ℂ)
private def cert1_a_9 (x : ℂ) : ℂ := (-101534285129080709511699066502400 : ℂ) * x + (221400886566249937850773845185152 : ℂ)
private def cert1_a_10 (_x : ℂ) : ℂ := (46078239296163155486022111452160 : ℂ)
private def cert1_a (x z : ℂ) : ℂ := cert1_a_10 x * z ^ 10 + cert1_a_9 x * z ^ 9 + cert1_a_8 x * z ^ 8 + cert1_a_7 x * z ^ 7 + cert1_a_6 x * z ^ 6 + cert1_a_5 x * z ^ 5 + cert1_a_4 x * z ^ 4 + cert1_a_3 x * z ^ 3 + cert1_a_2 x * z ^ 2 + cert1_a_1 x * z + cert1_a_0 x

private def cert1_b_0 (x : ℂ) : ℂ := (-11854829421423884960823568173 : ℂ) * x ^ 9 + (-6618051482373201947848828525 : ℂ) * x ^ 8 + (-75165534919690794673890061595 : ℂ) * x ^ 7 + (-1481707758602528338495378712937 : ℂ) * x ^ 6 + (3606456591674394963139927794316 : ℂ) * x ^ 5 + (8067442970494079737869723554004 : ℂ) * x ^ 4 + (-15015999731272356206268305308064 : ℂ) * x ^ 3 + (-8316775761193567435167386903520 : ℂ) * x ^ 2 + (14909026059788614267499307558912 : ℂ) * x + (-2288295486206500719929143721984 : ℂ)
private def cert1_b_1 (x : ℂ) : ℂ := (-11224134176418596522036513722 : ℂ) * x ^ 9 + (-102217765939477671428122569811 : ℂ) * x ^ 8 + (-99071992271017288375792864788 : ℂ) * x ^ 7 + (-264227252051485365502796808689 : ℂ) * x ^ 6 + (12278707450392549302669535734874 : ℂ) * x ^ 5 + (31498600710150201383925627529620 : ℂ) * x ^ 4 + (-93552081674613879896389782220952 : ℂ) * x ^ 3 + (-56515880441091753205402996854144 : ℂ) * x ^ 2 + (144476897069245313820143475112896 : ℂ) * x + (-40422875041154819089904230842496 : ℂ)
private def cert1_b_2 (x : ℂ) : ℂ := (-92846826899804036489328276257 : ℂ) * x ^ 8 + (419552340012258467684700295021 : ℂ) * x ^ 7 + (7750949550670774232069524220996 : ℂ) * x ^ 6 + (1448792287480789215879163577416 : ℂ) * x ^ 5 + (6533579078532210405899232903316 : ℂ) * x ^ 4 + (-183697200907124437365487932721544 : ℂ) * x ^ 3 + (-122579680750064350063263856178336 : ℂ) * x ^ 2 + (570853361543378063769461090764960 : ℂ) * x + (-268055032585610534313796465857600 : ℂ)
private def cert1_b_3 (x : ℂ) : ℂ := (337168323022862560114047846196 : ℂ) * x ^ 7 + (2377443828836377608737199700161 : ℂ) * x ^ 6 + (-19924095445268500494493979364354 : ℂ) * x ^ 5 + (-97669417299618493907301048651712 : ℂ) * x ^ 4 + (-62641573111088580395768435426112 : ℂ) * x ^ 3 + (-2197589019170567982905223275008 : ℂ) * x ^ 2 + (1131929106643673724396043979048736 : ℂ) * x + (-895641584431291687587753037646720 : ℂ)
private def cert1_b_4 (x : ℂ) : ℂ := (-6321668367764187777708430059742 : ℂ) * x ^ 6 + (-1195713697414462190220860527592 : ℂ) * x ^ 5 + (-57302037360531209515599330754508 : ℂ) * x ^ 4 + (153755289880025231401563358145048 : ℂ) * x ^ 3 + (338108007300079979329315848350896 : ℂ) * x ^ 2 + (1021465672082959197049260883810176 : ℂ) * x + (-1600704758803966066991799914532096 : ℂ)
private def cert1_b_5 (x : ℂ) : ℂ := (2638753189743231090875370985888 : ℂ) * x ^ 6 + (2101028309689445007167242562836 : ℂ) * x ^ 5 + (86256893697262768743880446545300 : ℂ) * x ^ 4 + (79308533951535754791925677597128 : ℂ) * x ^ 3 + (350064126132937009851712224122160 : ℂ) * x ^ 2 + (5309417077007290429350373954848 : ℂ) * x + (-1377182307232445739731393959790784 : ℂ)
private def cert1_b_6 (x : ℂ) : ℂ := (-2259293456822605760697387660864 : ℂ) * x ^ 5 + (2913163558523504666068427900960 : ℂ) * x ^ 4 + (-57975647703264651586346430590912 : ℂ) * x ^ 3 + (-108899515513747404322428019919376 : ℂ) * x ^ 2 + (-588608605206554265854891621586336 : ℂ) * x + (-186178858244379684369677322115840 : ℂ)
private def cert1_b_7 (x : ℂ) : ℂ := (-12366816538944892535758987453440 : ℂ) * x ^ 4 + (5125364351583748752034998201680 : ℂ) * x ^ 3 + (-227939747394057162370284986541792 : ℂ) * x ^ 2 + (-139920839789315871538211162936512 : ℂ) * x + (495393828614610984579521149755904 : ℂ)
private def cert1_b_8 (x : ℂ) : ℂ := (5969111415420493480469836747584 : ℂ) * x ^ 3 + (57285037008050463568291711229184 : ℂ) * x ^ 2 + (137558435569888277227818909845888 : ℂ) * x + (234514341762503175084863829360512 : ℂ)
private def cert1_b_9 (x : ℂ) : ℂ := (10153428512908070951169906650240 : ℂ) * x ^ 2 + (-13983152669551475480987074151616 : ℂ) * x + (-10481446958006474777196574481792 : ℂ)
private def cert1_b_10 (x : ℂ) : ℂ := (-4607823929616315548602211145216 : ℂ) * x + (-26842037442497156132252601045888 : ℂ)
private def cert1_b (x z : ℂ) : ℂ := cert1_b_10 x * z ^ 10 + cert1_b_9 x * z ^ 9 + cert1_b_8 x * z ^ 8 + cert1_b_7 x * z ^ 7 + cert1_b_6 x * z ^ 6 + cert1_b_5 x * z ^ 5 + cert1_b_4 x * z ^ 4 + cert1_b_3 x * z ^ 3 + cert1_b_2 x * z ^ 2 + cert1_b_1 x * z + cert1_b_0 x

private def cert1_c_0 (x : ℂ) : ℂ := (5275447644673476796900359607 : ℂ) * x ^ 6 + (-1379553707657355604849425326500 : ℂ) * x ^ 5 + (1388191218023444508252635727932 : ℂ) * x ^ 4 + (7816981801306145453245156227088 : ℂ) * x ^ 3 + (-7426154438781839509160938568064 : ℂ) * x ^ 2 + (-9848008106080436169004950510976 : ℂ) * x + (8943765292839587543862647168768 : ℂ)
private def cert1_c_1 (x : ℂ) : ℂ := (146324505081053488514997022788 : ℂ) * x ^ 6 + (-4178126572227299909349411396296 : ℂ) * x ^ 5 + (4192637815568353060274642443616 : ℂ) * x ^ 4 + (50938664784055851310288620562128 : ℂ) * x ^ 3 + (-48056478701507418459422942267968 : ℂ) * x ^ 2 + (-100664121828725835134450977006400 : ℂ) * x + (92510029168193812671869220448256 : ℂ)
private def cert1_c_2 (x : ℂ) : ℂ := (280868656560089943056893795080 : ℂ) * x ^ 6 + (1320305145156909777312811694872 : ℂ) * x ^ 5 + (-4150665761546711816083841783524 : ℂ) * x ^ 4 + (103981575887344594066649595512896 : ℂ) * x ^ 3 + (-95056936542283483013156331238208 : ℂ) * x ^ 2 + (-411951734572594289402512354755008 : ℂ) * x + (400969760674978634210871557463488 : ℂ)
private def cert1_c_3 (x : ℂ) : ℂ := (9862458336438164263778576695642 : ℂ) * x ^ 5 + (-22866841673994432225253898954840 : ℂ) * x ^ 4 + (20969231955486697237344705959256 : ℂ) * x ^ 3 + (6891861047683205474448687870240 : ℂ) * x ^ 2 + (-809815372424683268655382696640064 : ℂ) * x + (912930941863761005160139156054848 : ℂ)
private def cert1_c_4 (x : ℂ) : ℂ := (-1288918484670050583743799995614 : ℂ) * x ^ 5 + (-10506281812745567788854784292948 : ℂ) * x ^ 4 + (-144745892749096374850376451422048 : ℂ) * x ^ 3 + (240699753537319050885565443235088 : ℂ) * x ^ 2 + (-623774708904217993540406267922528 : ℂ) * x + (1055562782401884099828475761932992 : ℂ)
private def cert1_c_5 (x : ℂ) : ℂ := (-7108801575690766246098950689060 : ℂ) * x ^ 5 + (14631145349961619836657412207728 : ℂ) * x ^ 4 + (-65771427613749179114868948446032 : ℂ) * x ^ 3 + (230099732710993724170025379670064 : ℂ) * x ^ 2 + (259168815990312339763822131675008 : ℂ) * x + (283574739470484427415256022669248 : ℂ)
private def cert1_c_6 (x : ℂ) : ℂ := (2638753189743231090875370985888 : ℂ) * x ^ 5 + (-839386903506896943945980979920 : ℂ) * x ^ 4 + (91303527840609378576120112134792 : ℂ) * x ^ 3 + (-49329556104732312220167430428752 : ℂ) * x ^ 2 + (595687259033677716926118119564352 : ℂ) * x + (-665900230502208368579328529800384 : ℂ)
private def cert1_c_7 (x : ℂ) : ℂ := (-2259293456822605760697387660864 : ℂ) * x ^ 4 + (11442553613008168529479483494416 : ℂ) * x ^ 3 + (-110559881433310342901217562497056 : ℂ) * x ^ 2 + (9172658435404057021173144092768 : ℂ) * x + (-571467671402928730771625362061376 : ℂ)
private def cert1_c_8 (x : ℂ) : ℂ := (-12366816538944892535758987453440 : ℂ) * x ^ 3 + (19942189557108058506595558788128 : ℂ) * x ^ 2 + (-214727254240058007065268298878976 : ℂ) * x + (101061137070614234807419895169024 : ℂ)
private def cert1_c_9 (x : ℂ) : ℂ := (5969111415420493480469836747584 : ℂ) * x ^ 2 + (26072374949210510214521261862336 : ℂ) * x + (179485189114054048573255001626880 : ℂ)
private def cert1_c_10 (x : ℂ) : ℂ := (10153428512908070951169906650240 : ℂ) * x + (-29432116330491024946904855768320 : ℂ)
private def cert1_c_11 (_x : ℂ) : ℂ := (-4607823929616315548602211145216 : ℂ)
private def cert1_c (x z : ℂ) : ℂ := cert1_c_11 x * z ^ 11 + cert1_c_10 x * z ^ 10 + cert1_c_9 x * z ^ 9 + cert1_c_8 x * z ^ 8 + cert1_c_7 x * z ^ 7 + cert1_c_6 x * z ^ 6 + cert1_c_5 x * z ^ 5 + cert1_c_4 x * z ^ 4 + cert1_c_3 x * z ^ 3 + cert1_c_2 x * z ^ 2 + cert1_c_1 x * z + cert1_c_0 x

private lemma cert1_coeff_0 (x : ℂ) : cert1_a_0 x * C10_0 x + cert1_b_0 x * C10x_0 x + cert1_c_0 x * C10z_0 x = (4290383457748440111341568 : ℂ) * x ^ 15 + (17161533830993760445366272 : ℂ) * x ^ 13 + (755107488563725459596115968 : ℂ) * x ^ 12 + (480522947267825292470255616 : ℂ) * x ^ 11 + (3020429954254901838384463872 : ℂ) * x ^ 10 + (26360115964406416044082593792 : ℂ) * x ^ 9 + (-20868425138488412701565386752 : ℂ) * x ^ 7 + (4393352660734402674013765632 : ℂ) * x ^ 5 := by
  unfold C10_0 C10x_0 C10z_0 cert1_a_0 cert1_b_0 cert1_c_0; ring

private lemma cert1_coeff_1 (x : ℂ) : cert1_a_0 x * C10_1 x + cert1_a_1 x * C10_0 x + cert1_b_0 x * C10x_1 x + cert1_b_1 x * C10x_0 x + cert1_c_0 x * C10z_1 x + cert1_c_1 x * C10z_0 x = (25742300746490640668049408 : ℂ) * x ^ 14 + (102969202985962562672197632 : ℂ) * x ^ 12 + (4530644931382352757576695808 : ℂ) * x ^ 11 + (2883137683606951754821533696 : ℂ) * x ^ 10 + (18122579725529411030306783232 : ℂ) * x ^ 9 + (158160695786438496264495562752 : ℂ) * x ^ 8 + (-125210550830930476209392320512 : ℂ) * x ^ 6 + (26360115964406416044082593792 : ℂ) * x ^ 4 := by
  unfold C10_0 C10_1 C10x_0 C10x_1 C10z_0 C10z_1 cert1_a_0 cert1_a_1 cert1_b_0 cert1_b_1 cert1_c_0 cert1_c_1; ring

private lemma cert1_coeff_2 (x : ℂ) : cert1_a_0 x * C10_2 x + cert1_a_1 x * C10_1 x + cert1_a_2 x * C10_0 x + cert1_b_0 x * C10x_2 x + cert1_b_1 x * C10x_1 x + cert1_b_2 x * C10x_0 x + cert1_c_0 x * C10z_2 x + cert1_c_1 x * C10z_1 x + cert1_c_2 x * C10z_0 x = (-51484601492981281336098816 : ℂ) * x ^ 13 + (-205938405971925125344395264 : ℂ) * x ^ 11 + (-9061289862764705515153391616 : ℂ) * x ^ 10 + (-5766275367213903509643067392 : ℂ) * x ^ 9 + (-36245159451058822060613566464 : ℂ) * x ^ 8 + (-316321391572876992528991125504 : ℂ) * x ^ 7 + (250421101661860952418784641024 : ℂ) * x ^ 5 + (-52720231928812832088165187584 : ℂ) * x ^ 3 := by
  unfold C10_0 C10_1 C10_2 C10x_0 C10x_1 C10x_2 C10z_0 C10z_1 C10z_2 cert1_a_0 cert1_a_1 cert1_a_2 cert1_b_0 cert1_b_1 cert1_b_2 cert1_c_0 cert1_c_1 cert1_c_2; ring

private lemma cert1_coeff_3 (x : ℂ) : cert1_a_0 x * C10_3 x + cert1_a_1 x * C10_2 x + cert1_a_2 x * C10_1 x + cert1_a_3 x * C10_0 x + cert1_b_0 x * C10x_3 x + cert1_b_1 x * C10x_2 x + cert1_b_2 x * C10x_1 x + cert1_b_3 x * C10x_0 x + cert1_c_0 x * C10z_3 x + cert1_c_1 x * C10z_2 x + cert1_c_2 x * C10z_1 x + cert1_c_3 x * C10z_0 x = (-137292270647950083562930176 : ℂ) * x ^ 12 + (-549169082591800334251720704 : ℂ) * x ^ 10 + (-24163439634039214707075710976 : ℂ) * x ^ 9 + (-15376734312570409359048179712 : ℂ) * x ^ 8 + (-96653758536156858828302843904 : ℂ) * x ^ 7 + (-843523710861005313410643001344 : ℂ) * x ^ 6 + (667789604431629206450092376064 : ℂ) * x ^ 4 + (-140587285143500885568440500224 : ℂ) * x ^ 2 := by
  unfold C10_0 C10_1 C10_2 C10_3 C10x_0 C10x_1 C10x_2 C10x_3 C10z_0 C10z_1 C10z_2 C10z_3 cert1_a_0 cert1_a_1 cert1_a_2 cert1_a_3 cert1_b_0 cert1_b_1 cert1_b_2 cert1_b_3 cert1_c_0 cert1_c_1 cert1_c_2 cert1_c_3; ring

private lemma cert1_coeff_4 (x : ℂ) : cert1_a_0 x * C10_4 x + cert1_a_1 x * C10_3 x + cert1_a_2 x * C10_2 x + cert1_a_3 x * C10_1 x + cert1_a_4 x * C10_0 x + cert1_b_0 x * C10x_4 x + cert1_b_1 x * C10x_3 x + cert1_b_2 x * C10x_2 x + cert1_b_3 x * C10x_1 x + cert1_b_4 x * C10x_0 x + cert1_c_0 x * C10z_4 x + cert1_c_1 x * C10z_3 x + cert1_c_2 x * C10z_2 x + cert1_c_3 x * C10z_1 x + cert1_c_4 x * C10z_0 x = (68646135323975041781465088 : ℂ) * x ^ 11 + (274584541295900167125860352 : ℂ) * x ^ 9 + (12081719817019607353537855488 : ℂ) * x ^ 8 + (7688367156285204679524089856 : ℂ) * x ^ 7 + (48326879268078429414151421952 : ℂ) * x ^ 6 + (421761855430502656705321500672 : ℂ) * x ^ 5 + (-333894802215814603225046188032 : ℂ) * x ^ 3 + (70293642571750442784220250112 : ℂ) * x := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 cert1_a_0 cert1_a_1 cert1_a_2 cert1_a_3 cert1_a_4 cert1_b_0 cert1_b_1 cert1_b_2 cert1_b_3 cert1_b_4 cert1_c_0 cert1_c_1 cert1_c_2 cert1_c_3 cert1_c_4; ring

private lemma cert1_coeff_5 (x : ℂ) : cert1_a_0 x * C10_5 x + cert1_a_1 x * C10_4 x + cert1_a_2 x * C10_3 x + cert1_a_3 x * C10_2 x + cert1_a_4 x * C10_1 x + cert1_a_5 x * C10_0 x + cert1_b_0 x * C10x_5 x + cert1_b_1 x * C10x_4 x + cert1_b_2 x * C10x_3 x + cert1_b_3 x * C10x_2 x + cert1_b_4 x * C10x_1 x + cert1_b_5 x * C10x_0 x + cert1_c_0 x * C10z_5 x + cert1_c_1 x * C10z_4 x + cert1_c_2 x * C10z_3 x + cert1_c_3 x * C10z_2 x + cert1_c_4 x * C10z_1 x + cert1_c_5 x * C10z_0 x = (137292270647950083562930176 : ℂ) * x ^ 10 + (549169082591800334251720704 : ℂ) * x ^ 8 + (24163439634039214707075710976 : ℂ) * x ^ 7 + (15376734312570409359048179712 : ℂ) * x ^ 6 + (96653758536156858828302843904 : ℂ) * x ^ 5 + (843523710861005313410643001344 : ℂ) * x ^ 4 + (-667789604431629206450092376064 : ℂ) * x ^ 2 + (140587285143500885568440500224 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 cert1_a_0 cert1_a_1 cert1_a_2 cert1_a_3 cert1_a_4 cert1_a_5 cert1_b_0 cert1_b_1 cert1_b_2 cert1_b_3 cert1_b_4 cert1_b_5 cert1_c_0 cert1_c_1 cert1_c_2 cert1_c_3 cert1_c_4 cert1_c_5; ring

private lemma cert1_coeff_6 (x : ℂ) : cert1_a_0 x * C10_6 x + cert1_a_1 x * C10_5 x + cert1_a_2 x * C10_4 x + cert1_a_3 x * C10_3 x + cert1_a_4 x * C10_2 x + cert1_a_5 x * C10_1 x + cert1_a_6 x * C10_0 x + cert1_b_0 x * C10x_6 x + cert1_b_1 x * C10x_5 x + cert1_b_2 x * C10x_4 x + cert1_b_3 x * C10x_3 x + cert1_b_4 x * C10x_2 x + cert1_b_5 x * C10x_1 x + cert1_b_6 x * C10x_0 x + cert1_c_0 x * C10z_6 x + cert1_c_1 x * C10z_5 x + cert1_c_2 x * C10z_4 x + cert1_c_3 x * C10z_3 x + cert1_c_4 x * C10z_2 x + cert1_c_5 x * C10z_1 x + cert1_c_6 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 cert1_a_0 cert1_a_1 cert1_a_2 cert1_a_3 cert1_a_4 cert1_a_5 cert1_a_6 cert1_b_0 cert1_b_1 cert1_b_2 cert1_b_3 cert1_b_4 cert1_b_5 cert1_b_6 cert1_c_0 cert1_c_1 cert1_c_2 cert1_c_3 cert1_c_4 cert1_c_5 cert1_c_6; ring

private lemma cert1_coeff_7 (x : ℂ) : cert1_a_0 x * C10_7 x + cert1_a_1 x * C10_6 x + cert1_a_2 x * C10_5 x + cert1_a_3 x * C10_4 x + cert1_a_4 x * C10_3 x + cert1_a_5 x * C10_2 x + cert1_a_6 x * C10_1 x + cert1_a_7 x * C10_0 x + cert1_b_0 x * C10x_7 x + cert1_b_1 x * C10x_6 x + cert1_b_2 x * C10x_5 x + cert1_b_3 x * C10x_4 x + cert1_b_4 x * C10x_3 x + cert1_b_5 x * C10x_2 x + cert1_b_6 x * C10x_1 x + cert1_b_7 x * C10x_0 x + cert1_c_0 x * C10z_7 x + cert1_c_1 x * C10z_6 x + cert1_c_2 x * C10z_5 x + cert1_c_3 x * C10z_4 x + cert1_c_4 x * C10z_3 x + cert1_c_5 x * C10z_2 x + cert1_c_6 x * C10z_1 x + cert1_c_7 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 cert1_a_0 cert1_a_1 cert1_a_2 cert1_a_3 cert1_a_4 cert1_a_5 cert1_a_6 cert1_a_7 cert1_b_0 cert1_b_1 cert1_b_2 cert1_b_3 cert1_b_4 cert1_b_5 cert1_b_6 cert1_b_7 cert1_c_0 cert1_c_1 cert1_c_2 cert1_c_3 cert1_c_4 cert1_c_5 cert1_c_6 cert1_c_7; ring

private lemma cert1_coeff_8 (x : ℂ) : cert1_a_0 x * C10_8 x + cert1_a_1 x * C10_7 x + cert1_a_2 x * C10_6 x + cert1_a_3 x * C10_5 x + cert1_a_4 x * C10_4 x + cert1_a_5 x * C10_3 x + cert1_a_6 x * C10_2 x + cert1_a_7 x * C10_1 x + cert1_a_8 x * C10_0 x + cert1_b_0 x * C10x_8 x + cert1_b_1 x * C10x_7 x + cert1_b_2 x * C10x_6 x + cert1_b_3 x * C10x_5 x + cert1_b_4 x * C10x_4 x + cert1_b_5 x * C10x_3 x + cert1_b_6 x * C10x_2 x + cert1_b_7 x * C10x_1 x + cert1_b_8 x * C10x_0 x + cert1_c_0 x * C10z_8 x + cert1_c_1 x * C10z_7 x + cert1_c_2 x * C10z_6 x + cert1_c_3 x * C10z_5 x + cert1_c_4 x * C10z_4 x + cert1_c_5 x * C10z_3 x + cert1_c_6 x * C10z_2 x + cert1_c_7 x * C10z_1 x + cert1_c_8 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 cert1_a_0 cert1_a_1 cert1_a_2 cert1_a_3 cert1_a_4 cert1_a_5 cert1_a_6 cert1_a_7 cert1_a_8 cert1_b_0 cert1_b_1 cert1_b_2 cert1_b_3 cert1_b_4 cert1_b_5 cert1_b_6 cert1_b_7 cert1_b_8 cert1_c_0 cert1_c_1 cert1_c_2 cert1_c_3 cert1_c_4 cert1_c_5 cert1_c_6 cert1_c_7 cert1_c_8; ring

private lemma cert1_coeff_9 (x : ℂ) : cert1_a_0 x * C10_9 x + cert1_a_1 x * C10_8 x + cert1_a_2 x * C10_7 x + cert1_a_3 x * C10_6 x + cert1_a_4 x * C10_5 x + cert1_a_5 x * C10_4 x + cert1_a_6 x * C10_3 x + cert1_a_7 x * C10_2 x + cert1_a_8 x * C10_1 x + cert1_a_9 x * C10_0 x + cert1_b_0 x * C10x_9 x + cert1_b_1 x * C10x_8 x + cert1_b_2 x * C10x_7 x + cert1_b_3 x * C10x_6 x + cert1_b_4 x * C10x_5 x + cert1_b_5 x * C10x_4 x + cert1_b_6 x * C10x_3 x + cert1_b_7 x * C10x_2 x + cert1_b_8 x * C10x_1 x + cert1_b_9 x * C10x_0 x + cert1_c_0 x * C10z_9 x + cert1_c_1 x * C10z_8 x + cert1_c_2 x * C10z_7 x + cert1_c_3 x * C10z_6 x + cert1_c_4 x * C10z_5 x + cert1_c_5 x * C10z_4 x + cert1_c_6 x * C10z_3 x + cert1_c_7 x * C10z_2 x + cert1_c_8 x * C10z_1 x + cert1_c_9 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert1_a_0 cert1_a_1 cert1_a_2 cert1_a_3 cert1_a_4 cert1_a_5 cert1_a_6 cert1_a_7 cert1_a_8 cert1_a_9 cert1_b_0 cert1_b_1 cert1_b_2 cert1_b_3 cert1_b_4 cert1_b_5 cert1_b_6 cert1_b_7 cert1_b_8 cert1_b_9 cert1_c_0 cert1_c_1 cert1_c_2 cert1_c_3 cert1_c_4 cert1_c_5 cert1_c_6 cert1_c_7 cert1_c_8 cert1_c_9; ring

private lemma cert1_coeff_10 (x : ℂ) : cert1_a_0 x * C10_10 x + cert1_a_1 x * C10_9 x + cert1_a_2 x * C10_8 x + cert1_a_3 x * C10_7 x + cert1_a_4 x * C10_6 x + cert1_a_5 x * C10_5 x + cert1_a_6 x * C10_4 x + cert1_a_7 x * C10_3 x + cert1_a_8 x * C10_2 x + cert1_a_9 x * C10_1 x + cert1_a_10 x * C10_0 x + cert1_b_1 x * C10x_9 x + cert1_b_2 x * C10x_8 x + cert1_b_3 x * C10x_7 x + cert1_b_4 x * C10x_6 x + cert1_b_5 x * C10x_5 x + cert1_b_6 x * C10x_4 x + cert1_b_7 x * C10x_3 x + cert1_b_8 x * C10x_2 x + cert1_b_9 x * C10x_1 x + cert1_b_10 x * C10x_0 x + cert1_c_1 x * C10z_9 x + cert1_c_2 x * C10z_8 x + cert1_c_3 x * C10z_7 x + cert1_c_4 x * C10z_6 x + cert1_c_5 x * C10z_5 x + cert1_c_6 x * C10z_4 x + cert1_c_7 x * C10z_3 x + cert1_c_8 x * C10z_2 x + cert1_c_9 x * C10z_1 x + cert1_c_10 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_0 C10_1 C10_10 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert1_a_0 cert1_a_1 cert1_a_10 cert1_a_2 cert1_a_3 cert1_a_4 cert1_a_5 cert1_a_6 cert1_a_7 cert1_a_8 cert1_a_9 cert1_b_1 cert1_b_10 cert1_b_2 cert1_b_3 cert1_b_4 cert1_b_5 cert1_b_6 cert1_b_7 cert1_b_8 cert1_b_9 cert1_c_1 cert1_c_10 cert1_c_2 cert1_c_3 cert1_c_4 cert1_c_5 cert1_c_6 cert1_c_7 cert1_c_8 cert1_c_9; ring

private lemma cert1_coeff_11 (x : ℂ) : cert1_a_1 x * C10_10 x + cert1_a_2 x * C10_9 x + cert1_a_3 x * C10_8 x + cert1_a_4 x * C10_7 x + cert1_a_5 x * C10_6 x + cert1_a_6 x * C10_5 x + cert1_a_7 x * C10_4 x + cert1_a_8 x * C10_3 x + cert1_a_9 x * C10_2 x + cert1_a_10 x * C10_1 x + cert1_b_2 x * C10x_9 x + cert1_b_3 x * C10x_8 x + cert1_b_4 x * C10x_7 x + cert1_b_5 x * C10x_6 x + cert1_b_6 x * C10x_5 x + cert1_b_7 x * C10x_4 x + cert1_b_8 x * C10x_3 x + cert1_b_9 x * C10x_2 x + cert1_b_10 x * C10x_1 x + cert1_c_2 x * C10z_9 x + cert1_c_3 x * C10z_8 x + cert1_c_4 x * C10z_7 x + cert1_c_5 x * C10z_6 x + cert1_c_6 x * C10z_5 x + cert1_c_7 x * C10z_4 x + cert1_c_8 x * C10z_3 x + cert1_c_9 x * C10z_2 x + cert1_c_10 x * C10z_1 x + cert1_c_11 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_1 C10_10 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert1_a_1 cert1_a_10 cert1_a_2 cert1_a_3 cert1_a_4 cert1_a_5 cert1_a_6 cert1_a_7 cert1_a_8 cert1_a_9 cert1_b_10 cert1_b_2 cert1_b_3 cert1_b_4 cert1_b_5 cert1_b_6 cert1_b_7 cert1_b_8 cert1_b_9 cert1_c_10 cert1_c_11 cert1_c_2 cert1_c_3 cert1_c_4 cert1_c_5 cert1_c_6 cert1_c_7 cert1_c_8 cert1_c_9; ring

private lemma cert1_coeff_12 (x : ℂ) : cert1_a_2 x * C10_10 x + cert1_a_3 x * C10_9 x + cert1_a_4 x * C10_8 x + cert1_a_5 x * C10_7 x + cert1_a_6 x * C10_6 x + cert1_a_7 x * C10_5 x + cert1_a_8 x * C10_4 x + cert1_a_9 x * C10_3 x + cert1_a_10 x * C10_2 x + cert1_b_3 x * C10x_9 x + cert1_b_4 x * C10x_8 x + cert1_b_5 x * C10x_7 x + cert1_b_6 x * C10x_6 x + cert1_b_7 x * C10x_5 x + cert1_b_8 x * C10x_4 x + cert1_b_9 x * C10x_3 x + cert1_b_10 x * C10x_2 x + cert1_c_3 x * C10z_9 x + cert1_c_4 x * C10z_8 x + cert1_c_5 x * C10z_7 x + cert1_c_6 x * C10z_6 x + cert1_c_7 x * C10z_5 x + cert1_c_8 x * C10z_4 x + cert1_c_9 x * C10z_3 x + cert1_c_10 x * C10z_2 x + cert1_c_11 x * C10z_1 x = (0 : ℂ) := by
  unfold C10_10 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert1_a_10 cert1_a_2 cert1_a_3 cert1_a_4 cert1_a_5 cert1_a_6 cert1_a_7 cert1_a_8 cert1_a_9 cert1_b_10 cert1_b_3 cert1_b_4 cert1_b_5 cert1_b_6 cert1_b_7 cert1_b_8 cert1_b_9 cert1_c_10 cert1_c_11 cert1_c_3 cert1_c_4 cert1_c_5 cert1_c_6 cert1_c_7 cert1_c_8 cert1_c_9; ring

private lemma cert1_coeff_13 (x : ℂ) : cert1_a_3 x * C10_10 x + cert1_a_4 x * C10_9 x + cert1_a_5 x * C10_8 x + cert1_a_6 x * C10_7 x + cert1_a_7 x * C10_6 x + cert1_a_8 x * C10_5 x + cert1_a_9 x * C10_4 x + cert1_a_10 x * C10_3 x + cert1_b_4 x * C10x_9 x + cert1_b_5 x * C10x_8 x + cert1_b_6 x * C10x_7 x + cert1_b_7 x * C10x_6 x + cert1_b_8 x * C10x_5 x + cert1_b_9 x * C10x_4 x + cert1_b_10 x * C10x_3 x + cert1_c_4 x * C10z_9 x + cert1_c_5 x * C10z_8 x + cert1_c_6 x * C10z_7 x + cert1_c_7 x * C10z_6 x + cert1_c_8 x * C10z_5 x + cert1_c_9 x * C10z_4 x + cert1_c_10 x * C10z_3 x + cert1_c_11 x * C10z_2 x = (0 : ℂ) := by
  unfold C10_10 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert1_a_10 cert1_a_3 cert1_a_4 cert1_a_5 cert1_a_6 cert1_a_7 cert1_a_8 cert1_a_9 cert1_b_10 cert1_b_4 cert1_b_5 cert1_b_6 cert1_b_7 cert1_b_8 cert1_b_9 cert1_c_10 cert1_c_11 cert1_c_4 cert1_c_5 cert1_c_6 cert1_c_7 cert1_c_8 cert1_c_9; ring

private lemma cert1_coeff_14 (x : ℂ) : cert1_a_4 x * C10_10 x + cert1_a_5 x * C10_9 x + cert1_a_6 x * C10_8 x + cert1_a_7 x * C10_7 x + cert1_a_8 x * C10_6 x + cert1_a_9 x * C10_5 x + cert1_a_10 x * C10_4 x + cert1_b_5 x * C10x_9 x + cert1_b_6 x * C10x_8 x + cert1_b_7 x * C10x_7 x + cert1_b_8 x * C10x_6 x + cert1_b_9 x * C10x_5 x + cert1_b_10 x * C10x_4 x + cert1_c_5 x * C10z_9 x + cert1_c_6 x * C10z_8 x + cert1_c_7 x * C10z_7 x + cert1_c_8 x * C10z_6 x + cert1_c_9 x * C10z_5 x + cert1_c_10 x * C10z_4 x + cert1_c_11 x * C10z_3 x = (0 : ℂ) := by
  unfold C10_10 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert1_a_10 cert1_a_4 cert1_a_5 cert1_a_6 cert1_a_7 cert1_a_8 cert1_a_9 cert1_b_10 cert1_b_5 cert1_b_6 cert1_b_7 cert1_b_8 cert1_b_9 cert1_c_10 cert1_c_11 cert1_c_5 cert1_c_6 cert1_c_7 cert1_c_8 cert1_c_9; ring

private lemma cert1_coeff_15 (x : ℂ) : cert1_a_5 x * C10_10 x + cert1_a_6 x * C10_9 x + cert1_a_7 x * C10_8 x + cert1_a_8 x * C10_7 x + cert1_a_9 x * C10_6 x + cert1_a_10 x * C10_5 x + cert1_b_6 x * C10x_9 x + cert1_b_7 x * C10x_8 x + cert1_b_8 x * C10x_7 x + cert1_b_9 x * C10x_6 x + cert1_b_10 x * C10x_5 x + cert1_c_6 x * C10z_9 x + cert1_c_7 x * C10z_8 x + cert1_c_8 x * C10z_7 x + cert1_c_9 x * C10z_6 x + cert1_c_10 x * C10z_5 x + cert1_c_11 x * C10z_4 x = (0 : ℂ) := by
  unfold C10_10 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert1_a_10 cert1_a_5 cert1_a_6 cert1_a_7 cert1_a_8 cert1_a_9 cert1_b_10 cert1_b_6 cert1_b_7 cert1_b_8 cert1_b_9 cert1_c_10 cert1_c_11 cert1_c_6 cert1_c_7 cert1_c_8 cert1_c_9; ring

private lemma cert1_coeff_16 (x : ℂ) : cert1_a_6 x * C10_10 x + cert1_a_7 x * C10_9 x + cert1_a_8 x * C10_8 x + cert1_a_9 x * C10_7 x + cert1_a_10 x * C10_6 x + cert1_b_7 x * C10x_9 x + cert1_b_8 x * C10x_8 x + cert1_b_9 x * C10x_7 x + cert1_b_10 x * C10x_6 x + cert1_c_7 x * C10z_9 x + cert1_c_8 x * C10z_8 x + cert1_c_9 x * C10z_7 x + cert1_c_10 x * C10z_6 x + cert1_c_11 x * C10z_5 x = (0 : ℂ) := by
  unfold C10_10 C10_6 C10_7 C10_8 C10_9 C10x_6 C10x_7 C10x_8 C10x_9 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert1_a_10 cert1_a_6 cert1_a_7 cert1_a_8 cert1_a_9 cert1_b_10 cert1_b_7 cert1_b_8 cert1_b_9 cert1_c_10 cert1_c_11 cert1_c_7 cert1_c_8 cert1_c_9; ring

private lemma cert1_coeff_17 (x : ℂ) : cert1_a_7 x * C10_10 x + cert1_a_8 x * C10_9 x + cert1_a_9 x * C10_8 x + cert1_a_10 x * C10_7 x + cert1_b_8 x * C10x_9 x + cert1_b_9 x * C10x_8 x + cert1_b_10 x * C10x_7 x + cert1_c_8 x * C10z_9 x + cert1_c_9 x * C10z_8 x + cert1_c_10 x * C10z_7 x + cert1_c_11 x * C10z_6 x = (0 : ℂ) := by
  unfold C10_10 C10_7 C10_8 C10_9 C10x_7 C10x_8 C10x_9 C10z_6 C10z_7 C10z_8 C10z_9 cert1_a_10 cert1_a_7 cert1_a_8 cert1_a_9 cert1_b_10 cert1_b_8 cert1_b_9 cert1_c_10 cert1_c_11 cert1_c_8 cert1_c_9; ring

private lemma cert1_coeff_18 (x : ℂ) : cert1_a_8 x * C10_10 x + cert1_a_9 x * C10_9 x + cert1_a_10 x * C10_8 x + cert1_b_9 x * C10x_9 x + cert1_b_10 x * C10x_8 x + cert1_c_9 x * C10z_9 x + cert1_c_10 x * C10z_8 x + cert1_c_11 x * C10z_7 x = (0 : ℂ) := by
  unfold C10_10 C10_8 C10_9 C10x_8 C10x_9 C10z_7 C10z_8 C10z_9 cert1_a_10 cert1_a_8 cert1_a_9 cert1_b_10 cert1_b_9 cert1_c_10 cert1_c_11 cert1_c_9; ring

private lemma cert1_coeff_19 (x : ℂ) : cert1_a_9 x * C10_10 x + cert1_a_10 x * C10_9 x + cert1_b_10 x * C10x_9 x + cert1_c_10 x * C10z_9 x + cert1_c_11 x * C10z_8 x = (0 : ℂ) := by
  unfold C10_10 C10_9 C10x_9 C10z_8 C10z_9 cert1_a_10 cert1_a_9 cert1_b_10 cert1_c_10 cert1_c_11; ring

private lemma cert1_coeff_20 (x : ℂ) : cert1_a_10 x * C10_10 x + cert1_c_11 x * C10z_9 x = (0 : ℂ) := by
  unfold C10_10 C10z_9 cert1_a_10 cert1_c_11; ring

private lemma cert1_rhs (x z : ℂ) :
    ((4290383457748440111341568 : ℂ) * x ^ 15 + (17161533830993760445366272 : ℂ) * x ^ 13 + (755107488563725459596115968 : ℂ) * x ^ 12 + (480522947267825292470255616 : ℂ) * x ^ 11 + (3020429954254901838384463872 : ℂ) * x ^ 10 + (26360115964406416044082593792 : ℂ) * x ^ 9 + (-20868425138488412701565386752 : ℂ) * x ^ 7 + (4393352660734402674013765632 : ℂ) * x ^ 5) + ((25742300746490640668049408 : ℂ) * x ^ 14 + (102969202985962562672197632 : ℂ) * x ^ 12 + (4530644931382352757576695808 : ℂ) * x ^ 11 + (2883137683606951754821533696 : ℂ) * x ^ 10 + (18122579725529411030306783232 : ℂ) * x ^ 9 + (158160695786438496264495562752 : ℂ) * x ^ 8 + (-125210550830930476209392320512 : ℂ) * x ^ 6 + (26360115964406416044082593792 : ℂ) * x ^ 4) * z + ((-51484601492981281336098816 : ℂ) * x ^ 13 + (-205938405971925125344395264 : ℂ) * x ^ 11 + (-9061289862764705515153391616 : ℂ) * x ^ 10 + (-5766275367213903509643067392 : ℂ) * x ^ 9 + (-36245159451058822060613566464 : ℂ) * x ^ 8 + (-316321391572876992528991125504 : ℂ) * x ^ 7 + (250421101661860952418784641024 : ℂ) * x ^ 5 + (-52720231928812832088165187584 : ℂ) * x ^ 3) * z ^ 2 + ((-137292270647950083562930176 : ℂ) * x ^ 12 + (-549169082591800334251720704 : ℂ) * x ^ 10 + (-24163439634039214707075710976 : ℂ) * x ^ 9 + (-15376734312570409359048179712 : ℂ) * x ^ 8 + (-96653758536156858828302843904 : ℂ) * x ^ 7 + (-843523710861005313410643001344 : ℂ) * x ^ 6 + (667789604431629206450092376064 : ℂ) * x ^ 4 + (-140587285143500885568440500224 : ℂ) * x ^ 2) * z ^ 3 + ((68646135323975041781465088 : ℂ) * x ^ 11 + (274584541295900167125860352 : ℂ) * x ^ 9 + (12081719817019607353537855488 : ℂ) * x ^ 8 + (7688367156285204679524089856 : ℂ) * x ^ 7 + (48326879268078429414151421952 : ℂ) * x ^ 6 + (421761855430502656705321500672 : ℂ) * x ^ 5 + (-333894802215814603225046188032 : ℂ) * x ^ 3 + (70293642571750442784220250112 : ℂ) * x) * z ^ 4 + ((137292270647950083562930176 : ℂ) * x ^ 10 + (549169082591800334251720704 : ℂ) * x ^ 8 + (24163439634039214707075710976 : ℂ) * x ^ 7 + (15376734312570409359048179712 : ℂ) * x ^ 6 + (96653758536156858828302843904 : ℂ) * x ^ 5 + (843523710861005313410643001344 : ℂ) * x ^ 4 + (-667789604431629206450092376064 : ℂ) * x ^ 2 + (140587285143500885568440500224 : ℂ)) * z ^ 5 = (4290383457748440111341568 : ℂ) * (R5_hom x z * Pext_eval x) := by
  unfold R5_hom Pext_eval; ring

private lemma cert1_ideal (x z : ℂ) :
    cert1_a x z * C10 x z + cert1_b x z * C10_x x z + cert1_c x z * C10_z x z
      = (4290383457748440111341568 : ℂ) * (R5_hom x z * Pext_eval x) := by
  have hgroup : cert1_a x z * C10 x z + cert1_b x z * C10_x x z + cert1_c x z * C10_z x z
      = (cert1_a_0 x * C10_0 x + cert1_b_0 x * C10x_0 x + cert1_c_0 x * C10z_0 x) + (cert1_a_0 x * C10_1 x + cert1_a_1 x * C10_0 x + cert1_b_0 x * C10x_1 x + cert1_b_1 x * C10x_0 x + cert1_c_0 x * C10z_1 x + cert1_c_1 x * C10z_0 x) * z + (cert1_a_0 x * C10_2 x + cert1_a_1 x * C10_1 x + cert1_a_2 x * C10_0 x + cert1_b_0 x * C10x_2 x + cert1_b_1 x * C10x_1 x + cert1_b_2 x * C10x_0 x + cert1_c_0 x * C10z_2 x + cert1_c_1 x * C10z_1 x + cert1_c_2 x * C10z_0 x) * z ^ 2 + (cert1_a_0 x * C10_3 x + cert1_a_1 x * C10_2 x + cert1_a_2 x * C10_1 x + cert1_a_3 x * C10_0 x + cert1_b_0 x * C10x_3 x + cert1_b_1 x * C10x_2 x + cert1_b_2 x * C10x_1 x + cert1_b_3 x * C10x_0 x + cert1_c_0 x * C10z_3 x + cert1_c_1 x * C10z_2 x + cert1_c_2 x * C10z_1 x + cert1_c_3 x * C10z_0 x) * z ^ 3 + (cert1_a_0 x * C10_4 x + cert1_a_1 x * C10_3 x + cert1_a_2 x * C10_2 x + cert1_a_3 x * C10_1 x + cert1_a_4 x * C10_0 x + cert1_b_0 x * C10x_4 x + cert1_b_1 x * C10x_3 x + cert1_b_2 x * C10x_2 x + cert1_b_3 x * C10x_1 x + cert1_b_4 x * C10x_0 x + cert1_c_0 x * C10z_4 x + cert1_c_1 x * C10z_3 x + cert1_c_2 x * C10z_2 x + cert1_c_3 x * C10z_1 x + cert1_c_4 x * C10z_0 x) * z ^ 4 + (cert1_a_0 x * C10_5 x + cert1_a_1 x * C10_4 x + cert1_a_2 x * C10_3 x + cert1_a_3 x * C10_2 x + cert1_a_4 x * C10_1 x + cert1_a_5 x * C10_0 x + cert1_b_0 x * C10x_5 x + cert1_b_1 x * C10x_4 x + cert1_b_2 x * C10x_3 x + cert1_b_3 x * C10x_2 x + cert1_b_4 x * C10x_1 x + cert1_b_5 x * C10x_0 x + cert1_c_0 x * C10z_5 x + cert1_c_1 x * C10z_4 x + cert1_c_2 x * C10z_3 x + cert1_c_3 x * C10z_2 x + cert1_c_4 x * C10z_1 x + cert1_c_5 x * C10z_0 x) * z ^ 5 + (cert1_a_0 x * C10_6 x + cert1_a_1 x * C10_5 x + cert1_a_2 x * C10_4 x + cert1_a_3 x * C10_3 x + cert1_a_4 x * C10_2 x + cert1_a_5 x * C10_1 x + cert1_a_6 x * C10_0 x + cert1_b_0 x * C10x_6 x + cert1_b_1 x * C10x_5 x + cert1_b_2 x * C10x_4 x + cert1_b_3 x * C10x_3 x + cert1_b_4 x * C10x_2 x + cert1_b_5 x * C10x_1 x + cert1_b_6 x * C10x_0 x + cert1_c_0 x * C10z_6 x + cert1_c_1 x * C10z_5 x + cert1_c_2 x * C10z_4 x + cert1_c_3 x * C10z_3 x + cert1_c_4 x * C10z_2 x + cert1_c_5 x * C10z_1 x + cert1_c_6 x * C10z_0 x) * z ^ 6 + (cert1_a_0 x * C10_7 x + cert1_a_1 x * C10_6 x + cert1_a_2 x * C10_5 x + cert1_a_3 x * C10_4 x + cert1_a_4 x * C10_3 x + cert1_a_5 x * C10_2 x + cert1_a_6 x * C10_1 x + cert1_a_7 x * C10_0 x + cert1_b_0 x * C10x_7 x + cert1_b_1 x * C10x_6 x + cert1_b_2 x * C10x_5 x + cert1_b_3 x * C10x_4 x + cert1_b_4 x * C10x_3 x + cert1_b_5 x * C10x_2 x + cert1_b_6 x * C10x_1 x + cert1_b_7 x * C10x_0 x + cert1_c_0 x * C10z_7 x + cert1_c_1 x * C10z_6 x + cert1_c_2 x * C10z_5 x + cert1_c_3 x * C10z_4 x + cert1_c_4 x * C10z_3 x + cert1_c_5 x * C10z_2 x + cert1_c_6 x * C10z_1 x + cert1_c_7 x * C10z_0 x) * z ^ 7 + (cert1_a_0 x * C10_8 x + cert1_a_1 x * C10_7 x + cert1_a_2 x * C10_6 x + cert1_a_3 x * C10_5 x + cert1_a_4 x * C10_4 x + cert1_a_5 x * C10_3 x + cert1_a_6 x * C10_2 x + cert1_a_7 x * C10_1 x + cert1_a_8 x * C10_0 x + cert1_b_0 x * C10x_8 x + cert1_b_1 x * C10x_7 x + cert1_b_2 x * C10x_6 x + cert1_b_3 x * C10x_5 x + cert1_b_4 x * C10x_4 x + cert1_b_5 x * C10x_3 x + cert1_b_6 x * C10x_2 x + cert1_b_7 x * C10x_1 x + cert1_b_8 x * C10x_0 x + cert1_c_0 x * C10z_8 x + cert1_c_1 x * C10z_7 x + cert1_c_2 x * C10z_6 x + cert1_c_3 x * C10z_5 x + cert1_c_4 x * C10z_4 x + cert1_c_5 x * C10z_3 x + cert1_c_6 x * C10z_2 x + cert1_c_7 x * C10z_1 x + cert1_c_8 x * C10z_0 x) * z ^ 8 + (cert1_a_0 x * C10_9 x + cert1_a_1 x * C10_8 x + cert1_a_2 x * C10_7 x + cert1_a_3 x * C10_6 x + cert1_a_4 x * C10_5 x + cert1_a_5 x * C10_4 x + cert1_a_6 x * C10_3 x + cert1_a_7 x * C10_2 x + cert1_a_8 x * C10_1 x + cert1_a_9 x * C10_0 x + cert1_b_0 x * C10x_9 x + cert1_b_1 x * C10x_8 x + cert1_b_2 x * C10x_7 x + cert1_b_3 x * C10x_6 x + cert1_b_4 x * C10x_5 x + cert1_b_5 x * C10x_4 x + cert1_b_6 x * C10x_3 x + cert1_b_7 x * C10x_2 x + cert1_b_8 x * C10x_1 x + cert1_b_9 x * C10x_0 x + cert1_c_0 x * C10z_9 x + cert1_c_1 x * C10z_8 x + cert1_c_2 x * C10z_7 x + cert1_c_3 x * C10z_6 x + cert1_c_4 x * C10z_5 x + cert1_c_5 x * C10z_4 x + cert1_c_6 x * C10z_3 x + cert1_c_7 x * C10z_2 x + cert1_c_8 x * C10z_1 x + cert1_c_9 x * C10z_0 x) * z ^ 9 + (cert1_a_0 x * C10_10 x + cert1_a_1 x * C10_9 x + cert1_a_2 x * C10_8 x + cert1_a_3 x * C10_7 x + cert1_a_4 x * C10_6 x + cert1_a_5 x * C10_5 x + cert1_a_6 x * C10_4 x + cert1_a_7 x * C10_3 x + cert1_a_8 x * C10_2 x + cert1_a_9 x * C10_1 x + cert1_a_10 x * C10_0 x + cert1_b_1 x * C10x_9 x + cert1_b_2 x * C10x_8 x + cert1_b_3 x * C10x_7 x + cert1_b_4 x * C10x_6 x + cert1_b_5 x * C10x_5 x + cert1_b_6 x * C10x_4 x + cert1_b_7 x * C10x_3 x + cert1_b_8 x * C10x_2 x + cert1_b_9 x * C10x_1 x + cert1_b_10 x * C10x_0 x + cert1_c_1 x * C10z_9 x + cert1_c_2 x * C10z_8 x + cert1_c_3 x * C10z_7 x + cert1_c_4 x * C10z_6 x + cert1_c_5 x * C10z_5 x + cert1_c_6 x * C10z_4 x + cert1_c_7 x * C10z_3 x + cert1_c_8 x * C10z_2 x + cert1_c_9 x * C10z_1 x + cert1_c_10 x * C10z_0 x) * z ^ 10 + (cert1_a_1 x * C10_10 x + cert1_a_2 x * C10_9 x + cert1_a_3 x * C10_8 x + cert1_a_4 x * C10_7 x + cert1_a_5 x * C10_6 x + cert1_a_6 x * C10_5 x + cert1_a_7 x * C10_4 x + cert1_a_8 x * C10_3 x + cert1_a_9 x * C10_2 x + cert1_a_10 x * C10_1 x + cert1_b_2 x * C10x_9 x + cert1_b_3 x * C10x_8 x + cert1_b_4 x * C10x_7 x + cert1_b_5 x * C10x_6 x + cert1_b_6 x * C10x_5 x + cert1_b_7 x * C10x_4 x + cert1_b_8 x * C10x_3 x + cert1_b_9 x * C10x_2 x + cert1_b_10 x * C10x_1 x + cert1_c_2 x * C10z_9 x + cert1_c_3 x * C10z_8 x + cert1_c_4 x * C10z_7 x + cert1_c_5 x * C10z_6 x + cert1_c_6 x * C10z_5 x + cert1_c_7 x * C10z_4 x + cert1_c_8 x * C10z_3 x + cert1_c_9 x * C10z_2 x + cert1_c_10 x * C10z_1 x + cert1_c_11 x * C10z_0 x) * z ^ 11 + (cert1_a_2 x * C10_10 x + cert1_a_3 x * C10_9 x + cert1_a_4 x * C10_8 x + cert1_a_5 x * C10_7 x + cert1_a_6 x * C10_6 x + cert1_a_7 x * C10_5 x + cert1_a_8 x * C10_4 x + cert1_a_9 x * C10_3 x + cert1_a_10 x * C10_2 x + cert1_b_3 x * C10x_9 x + cert1_b_4 x * C10x_8 x + cert1_b_5 x * C10x_7 x + cert1_b_6 x * C10x_6 x + cert1_b_7 x * C10x_5 x + cert1_b_8 x * C10x_4 x + cert1_b_9 x * C10x_3 x + cert1_b_10 x * C10x_2 x + cert1_c_3 x * C10z_9 x + cert1_c_4 x * C10z_8 x + cert1_c_5 x * C10z_7 x + cert1_c_6 x * C10z_6 x + cert1_c_7 x * C10z_5 x + cert1_c_8 x * C10z_4 x + cert1_c_9 x * C10z_3 x + cert1_c_10 x * C10z_2 x + cert1_c_11 x * C10z_1 x) * z ^ 12 + (cert1_a_3 x * C10_10 x + cert1_a_4 x * C10_9 x + cert1_a_5 x * C10_8 x + cert1_a_6 x * C10_7 x + cert1_a_7 x * C10_6 x + cert1_a_8 x * C10_5 x + cert1_a_9 x * C10_4 x + cert1_a_10 x * C10_3 x + cert1_b_4 x * C10x_9 x + cert1_b_5 x * C10x_8 x + cert1_b_6 x * C10x_7 x + cert1_b_7 x * C10x_6 x + cert1_b_8 x * C10x_5 x + cert1_b_9 x * C10x_4 x + cert1_b_10 x * C10x_3 x + cert1_c_4 x * C10z_9 x + cert1_c_5 x * C10z_8 x + cert1_c_6 x * C10z_7 x + cert1_c_7 x * C10z_6 x + cert1_c_8 x * C10z_5 x + cert1_c_9 x * C10z_4 x + cert1_c_10 x * C10z_3 x + cert1_c_11 x * C10z_2 x) * z ^ 13 + (cert1_a_4 x * C10_10 x + cert1_a_5 x * C10_9 x + cert1_a_6 x * C10_8 x + cert1_a_7 x * C10_7 x + cert1_a_8 x * C10_6 x + cert1_a_9 x * C10_5 x + cert1_a_10 x * C10_4 x + cert1_b_5 x * C10x_9 x + cert1_b_6 x * C10x_8 x + cert1_b_7 x * C10x_7 x + cert1_b_8 x * C10x_6 x + cert1_b_9 x * C10x_5 x + cert1_b_10 x * C10x_4 x + cert1_c_5 x * C10z_9 x + cert1_c_6 x * C10z_8 x + cert1_c_7 x * C10z_7 x + cert1_c_8 x * C10z_6 x + cert1_c_9 x * C10z_5 x + cert1_c_10 x * C10z_4 x + cert1_c_11 x * C10z_3 x) * z ^ 14 + (cert1_a_5 x * C10_10 x + cert1_a_6 x * C10_9 x + cert1_a_7 x * C10_8 x + cert1_a_8 x * C10_7 x + cert1_a_9 x * C10_6 x + cert1_a_10 x * C10_5 x + cert1_b_6 x * C10x_9 x + cert1_b_7 x * C10x_8 x + cert1_b_8 x * C10x_7 x + cert1_b_9 x * C10x_6 x + cert1_b_10 x * C10x_5 x + cert1_c_6 x * C10z_9 x + cert1_c_7 x * C10z_8 x + cert1_c_8 x * C10z_7 x + cert1_c_9 x * C10z_6 x + cert1_c_10 x * C10z_5 x + cert1_c_11 x * C10z_4 x) * z ^ 15 + (cert1_a_6 x * C10_10 x + cert1_a_7 x * C10_9 x + cert1_a_8 x * C10_8 x + cert1_a_9 x * C10_7 x + cert1_a_10 x * C10_6 x + cert1_b_7 x * C10x_9 x + cert1_b_8 x * C10x_8 x + cert1_b_9 x * C10x_7 x + cert1_b_10 x * C10x_6 x + cert1_c_7 x * C10z_9 x + cert1_c_8 x * C10z_8 x + cert1_c_9 x * C10z_7 x + cert1_c_10 x * C10z_6 x + cert1_c_11 x * C10z_5 x) * z ^ 16 + (cert1_a_7 x * C10_10 x + cert1_a_8 x * C10_9 x + cert1_a_9 x * C10_8 x + cert1_a_10 x * C10_7 x + cert1_b_8 x * C10x_9 x + cert1_b_9 x * C10x_8 x + cert1_b_10 x * C10x_7 x + cert1_c_8 x * C10z_9 x + cert1_c_9 x * C10z_8 x + cert1_c_10 x * C10z_7 x + cert1_c_11 x * C10z_6 x) * z ^ 17 + (cert1_a_8 x * C10_10 x + cert1_a_9 x * C10_9 x + cert1_a_10 x * C10_8 x + cert1_b_9 x * C10x_9 x + cert1_b_10 x * C10x_8 x + cert1_c_9 x * C10z_9 x + cert1_c_10 x * C10z_8 x + cert1_c_11 x * C10z_7 x) * z ^ 18 + (cert1_a_9 x * C10_10 x + cert1_a_10 x * C10_9 x + cert1_b_10 x * C10x_9 x + cert1_c_10 x * C10z_9 x + cert1_c_11 x * C10z_8 x) * z ^ 19 + (cert1_a_10 x * C10_10 x + cert1_c_11 x * C10z_9 x) * z ^ 20 := by
    unfold cert1_a cert1_b cert1_c C10 C10_x C10x C10_z C10z; ring
  rw [hgroup, cert1_coeff_0, cert1_coeff_1, cert1_coeff_2, cert1_coeff_3, cert1_coeff_4, cert1_coeff_5, cert1_coeff_6, cert1_coeff_7, cert1_coeff_8, cert1_coeff_9, cert1_coeff_10, cert1_coeff_11, cert1_coeff_12, cert1_coeff_13, cert1_coeff_14, cert1_coeff_15, cert1_coeff_16, cert1_coeff_17, cert1_coeff_18, cert1_coeff_19, cert1_coeff_20, ← cert1_rhs]
  ring

private def cert3_a_0 (x : ℂ) : ℂ := (-204738134659173000889722315804090 : ℂ) * x ^ 8 + (-135268875743990075829982877778229 : ℂ) * x ^ 7 + (-579659972346939866218186772237493 : ℂ) * x ^ 6 + (-15730642386622774301802685248981102 : ℂ) * x ^ 5 + (40109479417467520183560393956200076 : ℂ) * x ^ 4 + (129289449598611844489975905637709832 : ℂ) * x ^ 3 + (-215680910745498664171023901539138528 : ℂ) * x ^ 2 + (-223658517653758463591058824991233984 : ℂ) * x + (259017100852781893821618439987863040 : ℂ)
private def cert3_a_1 (x : ℂ) : ℂ := (-281239375156525747605545233626190 : ℂ) * x ^ 8 + (-1356638986542133835221441050476489 : ℂ) * x ^ 7 + (1071069474427650843671336930838211 : ℂ) * x ^ 6 + (-5711155727836345428869580652743094 : ℂ) * x ^ 5 + (110873253956890775662644051415358424 : ℂ) * x ^ 4 + (524289076537919873023061597315027664 : ℂ) * x ^ 3 + (-1219736676668033982595711104282473264 : ℂ) * x ^ 2 + (-1843988224226977927374818400122972256 : ℂ) * x + (2385789155086976101302916432991659008 : ℂ)
private def cert3_a_2 (x : ℂ) : ℂ := (-2163347056006204202314102041724630 : ℂ) * x ^ 7 + (6085295979144284248167738199531286 : ℂ) * x ^ 6 + (110953734974120075883565345397757034 : ℂ) * x ^ 5 + (-72041331350634117608742810588808948 : ℂ) * x ^ 4 + (80998786720783236023615575133641496 : ℂ) * x ^ 3 + (-1906961351291050123488427782964414576 : ℂ) * x ^ 2 + (-5503609356680898790430672464944743232 : ℂ) * x + (8820413698097651173017931738947811840 : ℂ)
private def cert3_a_3 (x : ℂ) : ℂ := (5796721155061050519878677697564160 : ℂ) * x ^ 6 + (53744869533795967019714588901579832 : ℂ) * x ^ 5 + (-338783486553093076813262678603643624 : ℂ) * x ^ 4 + (-1671587904773293907470162942072517392 : ℂ) * x ^ 3 + (850324091727554248015027194353219936 : ℂ) * x ^ 2 + (-5895765294151283635767962455070429600 : ℂ) * x + (15526958061749399142817508993662974656 : ℂ)
private def cert3_a_4 (x : ℂ) : ℂ := (-97081000404947737765000394923500376 : ℂ) * x ^ 5 + (-17429113227696516103703068455794944 : ℂ) * x ^ 4 + (-1081206186123830845014477968475353064 : ℂ) * x ^ 3 + (4064166393444247763285207010086955760 : ℂ) * x ^ 2 + (2495460529319501177754881535277958208 : ℂ) * x + (9421359470587144653886285938221020160 : ℂ)
private def cert3_a_5 (x : ℂ) : ℂ := (45028611283715479694159418476422240 : ℂ) * x ^ 5 + (78775100074685420930725123513893944 : ℂ) * x ^ 4 + (1187414399076263626438944299707308384 : ℂ) * x ^ 3 + (1192071343192438588147286893533635728 : ℂ) * x ^ 2 + (8360070141379596677485436794297321248 : ℂ) * x + (-8844062310876156815549646470530641536 : ℂ)
private def cert3_a_6 (x : ℂ) : ℂ := (-58266201999350779681640885171328960 : ℂ) * x ^ 4 + (212622394934554293863268494876122912 : ℂ) * x ^ 3 + (-1932616576691790355256849047100375648 : ℂ) * x ^ 2 + (1318596972635455966761771039371945088 : ℂ) * x + (-14016768608098121507225936486263522752 : ℂ)
private def cert3_a_7 (x : ℂ) : ℂ := (-177314260482859964535776252948317440 : ℂ) * x ^ 3 + (-6909877494311613236601433495688544 : ℂ) * x ^ 2 + (-3322470705143436446921939898660642816 : ℂ) * x + (-669773356934642339427632259653775616 : ℂ)
private def cert3_a_8 (x : ℂ) : ℂ := (166083400606471513255003445189370240 : ℂ) * x ^ 2 + (164819976770312309427873573896894592 : ℂ) * x + (4548399798534148032112264668564247424 : ℂ)
private def cert3_a_9 (x : ℂ) : ℂ := (110157812499412243754841923869095680 : ℂ) * x + (-268291996156449916199085095317436032 : ℂ)
private def cert3_a_10 (_x : ℂ) : ℂ := (-88274422346588139628096176054343680 : ℂ)
private def cert3_a (x z : ℂ) : ℂ := cert3_a_10 x * z ^ 10 + cert3_a_9 x * z ^ 9 + cert3_a_8 x * z ^ 8 + cert3_a_7 x * z ^ 7 + cert3_a_6 x * z ^ 6 + cert3_a_5 x * z ^ 5 + cert3_a_4 x * z ^ 4 + cert3_a_3 x * z ^ 3 + cert3_a_2 x * z ^ 2 + cert3_a_1 x * z + cert3_a_0 x

private def cert3_b_0 (x : ℂ) : ℂ := (20473813465917300088972231580409 : ℂ) * x ^ 9 + (11479506227807277574101064619782 : ℂ) * x ^ 8 + (58865427958504988873305793919812 : ℂ) * x ^ 7 + (2248549131020048728001684904118368 : ℂ) * x ^ 6 + (-5754733873390082928928622293692670 : ℂ) * x ^ 5 + (-16507517131046338997912070192583512 : ℂ) * x ^ 4 + (31628121951497171803512224213416424 : ℂ) * x ^ 3 + (23892367058655353006247437096720256 : ℂ) * x ^ 2 + (-36090162355954898057822862342850752 : ℂ) * x + (2184732158581638588069962707151360 : ℂ)
private def cert3_b_1 (x : ℂ) : ℂ := (28123937515652574760554523362619 : ℂ) * x ^ 9 + (153325318368565426135060884291796 : ℂ) * x ^ 8 + (-104052816607065631912688818240875 : ℂ) * x ^ 7 + (2102447951880696332588203591249796 : ℂ) * x ^ 6 + (-19883348642541893373582583420619388 : ℂ) * x ^ 5 + (-70794576938227980722722420334601216 : ℂ) * x ^ 4 + (207748471736620020279025159476537464 : ℂ) * x ^ 3 + (178620741477693867156651966963762144 : ℂ) * x ^ 2 + (-364514171098110263130180424153623456 : ℂ) * x + (62416857093340782673928430451839232 : ℂ)
private def cert3_b_2 (x : ℂ) : ℂ := (244458643116272994991964727535082 : ℂ) * x ^ 8 + (-719711117945367384296465282707225 : ℂ) * x ^ 7 + (-12326556631135577627252119041869765 : ℂ) * x ^ 6 + (-836124893936058485578017088885186 : ℂ) * x ^ 5 + (-31405233339475334991983556905355448 : ℂ) * x ^ 4 + (428157680479162867945757674325426336 : ℂ) * x ^ 3 + (487083797585009376051593062028864528 : ℂ) * x ^ 2 + (-1487558184357522522492162856229533792 : ℂ) * x + (471620380706968502693418625176609408 : ℂ)
private def cert3_b_3 (x : ℂ) : ℂ := (-672700722577662954122557322572762 : ℂ) * x ^ 7 + (-8030929707733934376910036529175366 : ℂ) * x ^ 6 + (44487053737290796799614780681635342 : ℂ) * x ^ 5 + (182550742010848901390386788728640868 : ℂ) * x ^ 4 + (130370253755293421205025031503783632 : ℂ) * x ^ 3 + (465419821222341158642791027288950976 : ℂ) * x ^ 2 + (-3004963868758732546025993516297985216 : ℂ) * x + (1623107224885749594832176500572607168 : ℂ)
private def cert3_b_4 (x : ℂ) : ℂ := (10027997277706934319047316900777904 : ℂ) * x ^ 6 + (9547896252153685566686948762974022 : ℂ) * x ^ 5 + (137624140035583430599019386045094384 : ℂ) * x ^ 4 + (-464141867266750457880950667537389288 : ℂ) * x ^ 3 + (-296662470483453303605566337136018448 : ℂ) * x ^ 2 + (-2675928726336020165695607668400373312 : ℂ) * x + (2826850546445595452090352776459170368 : ℂ)
private def cert3_b_5 (x : ℂ) : ℂ := (-4502861128371547969415941847642224 : ℂ) * x ^ 6 + (-9843036978939987058448394399648664 : ℂ) * x ^ 5 + (-131812219630796895938518638052161392 : ℂ) * x ^ 4 + (-267950767878547161381118210951732640 : ℂ) * x ^ 3 + (-785070842816328229858224368671102464 : ℂ) * x ^ 2 + (209325074115067916164440041580046752 : ℂ) * x + (2203140263804849917032415217868541056 : ℂ)
private def cert3_b_6 (x : ℂ) : ℂ := (5826620199935077968164088517132896 : ℂ) * x ^ 5 + (-13473179017410225465175096789117400 : ℂ) * x ^ 4 + (172554489483312662602106692876428776 : ℂ) * x ^ 3 + (-76690096757254080625316629183313328 : ℂ) * x ^ 2 + (1851899827937438558821023242779597632 : ℂ) * x + (52289968599123794242803640998695488 : ℂ)
private def cert3_b_7 (x : ℂ) : ℂ := (17731426048285996453577625294831744 : ℂ) * x ^ 4 + (8283189048150875457038059643729824 : ℂ) * x ^ 3 + (399300327637792754652487510846180032 : ℂ) * x ^ 2 + (418982825189165020876385142153991648 : ℂ) * x + (-806483219036326068385998486898694848 : ℂ)
private def cert3_b_8 (x : ℂ) : ℂ := (-16608340060647151325500344518937024 : ℂ) * x ^ 3 + (-57483220746567926700103381223601792 : ℂ) * x ^ 2 + (-461797533654596596605819814342620032 : ℂ) * x + (-236626805659680487624312506662598272 : ℂ)
private def cert3_b_9 (x : ℂ) : ℂ := (-11015781249941224375484192386909568 : ℂ) * x ^ 2 + (29117659814480280872375646680132928 : ℂ) * x + (-7731891596834947908410207885391616 : ℂ)
private def cert3_b_10 (x : ℂ) : ℂ := (8827442234658813962809617605434368 : ℂ) * x + (25306594205911075546109341887535488 : ℂ)
private def cert3_b (x z : ℂ) : ℂ := cert3_b_10 x * z ^ 10 + cert3_b_9 x * z ^ 9 + cert3_b_8 x * z ^ 8 + cert3_b_7 x * z ^ 7 + cert3_b_6 x * z ^ 6 + cert3_b_5 x * z ^ 5 + cert3_b_4 x * z ^ 4 + cert3_b_3 x * z ^ 3 + cert3_b_2 x * z ^ 2 + cert3_b_1 x * z + cert3_b_0 x

private def cert3_c_0 (x : ℂ) : ℂ := (60928562935365194269457931060545 : ℂ) * x ^ 6 + (1936328750329020796201579554444556 : ℂ) * x ^ 5 + (-3587937006922246992237300342607628 : ℂ) * x ^ 4 + (-14407780678567174313721431998068928 : ℂ) * x ^ 3 + (20793300728069716798455758694673632 : ℂ) * x ^ 2 + (22308288688084096470290564255863552 : ℂ) * x + (-25683236869420025523354847728071168 : ℂ)
private def cert3_c_1 (x : ℂ) : ℂ := (-432488842368584223202962472625766 : ℂ) * x ^ 6 + (6267763329034317943158028464561680 : ℂ) * x ^ 5 + (-10968398670266170034331449838353036 : ℂ) * x ^ 4 + (-95750435784874468030399569508193616 : ℂ) * x ^ 3 + (142407824878596078376970124538821328 : ℂ) * x ^ 2 + (233754619063080801045101657454939776 : ℂ) * x + (-272364720162822735282905810503207424 : ℂ)
private def cert3_c_2 (x : ℂ) : ℂ := (-1127719329570170742894395959291056 : ℂ) * x ^ 6 + (-1900706607115940306457104726296702 : ℂ) * x ^ 5 + (6030397695786094054224886165452604 : ℂ) * x ^ 4 + (-191812406558508416584108958696870728 : ℂ) * x ^ 3 + (327815193134354512595720552224783088 : ℂ) * x ^ 2 + (974246929153229672111446179855750848 : ℂ) * x + (-1216195953198227874549418567327830656 : ℂ)
private def cert3_c_3 (x : ℂ) : ℂ := (-17115463727469234728005022166748192 : ℂ) * x ^ 5 + (47209280885700910683700717163517368 : ℂ) * x ^ 4 + (-17717833943056727087440392327298440 : ℂ) * x ^ 3 + (158235726486333524611087321068183312 : ℂ) * x ^ 2 + (1958663269937632307034789265721563872 : ℂ) * x + (-2884091155058105418447013995158791680 : ℂ)
private def cert3_c_4 (x : ℂ) : ℂ := (-652115960702231850472339534954022 : ℂ) * x ^ 5 + (33199022141742314209914018458671376 : ℂ) * x ^ 4 + (297207549327822763235074874126279360 : ℂ) * x ^ 3 + (-474236647951027363618210918545547424 : ℂ) * x ^ 2 + (1620561646464057463206157959307772256 : ℂ) * x + (-3592924848205984096706998240802558080 : ℂ)
private def cert3_c_5 (x : ℂ) : ℂ := (10746803937548660945440256904196252 : ℂ) * x ^ 5 + (-17417704949698504700499718076197416 : ℂ) * x ^ 4 + (138638978969662956897776183677209160 : ℂ) * x ^ 3 + (-653293858568753863168354583572390016 : ℂ) * x ^ 2 + (-400972322188765202748105119767491776 : ℂ) * x + (-1433718862811521996055638747779669504 : ℂ)
private def cert3_c_6 (x : ℂ) : ℂ := (-4502861128371547969415941847642224 : ℂ) * x ^ 5 + (-5030088200027185826296941934531456 : ℂ) * x ^ 4 + (-145168748674988518073590301878753176 : ℂ) * x ^ 3 + (-32386153133534066990334635082848896 : ℂ) * x ^ 2 + (-1336274313694028252307116474908462368 : ℂ) * x + (1724758867050016257621148071625753728 : ℂ)
private def cert3_c_7 (x : ℂ) : ℂ := (5826620199935077968164088517132896 : ℂ) * x ^ 4 + (-24506883375063303633501856252595024 : ℂ) * x ^ 3 + (256496234533700879062012911732664544 : ℂ) * x ^ 2 + (-182079349393651150747776656090129312 : ℂ) * x + (1933586086720016955643544247123676416 : ℂ)
private def cert3_c_8 (x : ℂ) : ℂ := (17731426048285996453577625294831744 : ℂ) * x ^ 3 + (-11449539750823588956161125922221856 : ℂ) * x ^ 2 + (376571905450963056579353307773018560 : ℂ) * x + (-24902423730458498562069073613276928 : ℂ)
private def cert3_c_9 (x : ℂ) : ℂ := (-16608340060647151325500344518937024 : ℂ) * x ^ 2 + (-16134031456488053152736725631244480 : ℂ) * x + (-516175647520575564613974192407020544 : ℂ)
private def cert3_c_10 (x : ℂ) : ℂ := (-11015781249941224375484192386909568 : ℂ) * x + (38187301270894913137329061325931520 : ℂ)
private def cert3_c_11 (_x : ℂ) : ℂ := (8827442234658813962809617605434368 : ℂ)
private def cert3_c (x z : ℂ) : ℂ := cert3_c_11 x * z ^ 11 + cert3_c_10 x * z ^ 10 + cert3_c_9 x * z ^ 9 + cert3_c_8 x * z ^ 8 + cert3_c_7 x * z ^ 7 + cert3_c_6 x * z ^ 6 + cert3_c_5 x * z ^ 5 + cert3_c_4 x * z ^ 4 + cert3_c_3 x * z ^ 3 + cert3_c_2 x * z ^ 2 + cert3_c_1 x * z + cert3_c_0 x

private lemma cert3_coeff_0 (x : ℂ) : cert3_a_0 x * C10_0 x + cert3_b_0 x * C10x_0 x + cert3_c_0 x * C10z_0 x = (-14615078343992225754018963456 : ℂ) * x ^ 14 + (6578286889006713543347503104 : ℂ) * x ^ 13 + (-68471810269797052530625314816 : ℂ) * x ^ 12 + (-2534308734003681844480504037376 : ℂ) * x ^ 11 + (-534366808043256873926527942656 : ℂ) * x ^ 10 + (-11096850100572046693570661056512 : ℂ) * x ^ 9 + (-84395871058168987104382660116480 : ℂ) * x ^ 8 + (29666634107055719972384085639168 : ℂ) * x ^ 7 + (28173819118755651358519197696000 : ℂ) * x ^ 6 + (7903410207573783336725816279040 : ℂ) * x ^ 5 := by
  unfold C10_0 C10x_0 C10z_0 cert3_a_0 cert3_b_0 cert3_c_0; ring

private lemma cert3_coeff_1 (x : ℂ) : cert3_a_0 x * C10_1 x + cert3_a_1 x * C10_0 x + cert3_b_0 x * C10x_1 x + cert3_b_1 x * C10x_0 x + cert3_c_0 x * C10z_1 x + cert3_c_1 x * C10z_0 x = (-87690470063953354524113780736 : ℂ) * x ^ 13 + (39469721334040281260085018624 : ℂ) * x ^ 12 + (-410830861618782315183751888896 : ℂ) * x ^ 11 + (-15205852404022091066883024224256 : ℂ) * x ^ 10 + (-3206200848259541243559167655936 : ℂ) * x ^ 9 + (-66581100603432280161423966339072 : ℂ) * x ^ 8 + (-506375226349013922626295960698880 : ℂ) * x ^ 7 + (177999804642334319834304513835008 : ℂ) * x ^ 6 + (210527956513324430158877486481408 : ℂ) * x ^ 5 + (47420461245442700020354897674240 : ℂ) * x ^ 4 := by
  unfold C10_0 C10_1 C10x_0 C10x_1 C10z_0 C10z_1 cert3_a_0 cert3_a_1 cert3_b_0 cert3_b_1 cert3_c_0 cert3_c_1; ring

private lemma cert3_coeff_2 (x : ℂ) : cert3_a_0 x * C10_2 x + cert3_a_1 x * C10_1 x + cert3_a_2 x * C10_0 x + cert3_b_0 x * C10x_2 x + cert3_b_1 x * C10x_1 x + cert3_b_2 x * C10x_0 x + cert3_c_0 x * C10z_2 x + cert3_c_1 x * C10z_1 x + cert3_c_2 x * C10z_0 x = (175380940127906709048227561472 : ℂ) * x ^ 12 + (-78939442668080562520170037248 : ℂ) * x ^ 11 + (821661723237564630367503777792 : ℂ) * x ^ 10 + (30411704808044182133766048448512 : ℂ) * x ^ 9 + (6412401696519082487118335311872 : ℂ) * x ^ 8 + (133162201206864560322847932678144 : ℂ) * x ^ 7 + (1012750452698027845252591921397760 : ℂ) * x ^ 6 + (-355999609284668639668609027670016 : ℂ) * x ^ 5 + (-89175578620324684255656570519552 : ℂ) * x ^ 4 + (-94840922490885400040709795348480 : ℂ) * x ^ 3 := by
  unfold C10_0 C10_1 C10_2 C10x_0 C10x_1 C10x_2 C10z_0 C10z_1 C10z_2 cert3_a_0 cert3_a_1 cert3_a_2 cert3_b_0 cert3_b_1 cert3_b_2 cert3_c_0 cert3_c_1 cert3_c_2; ring

private lemma cert3_coeff_3 (x : ℂ) : cert3_a_0 x * C10_3 x + cert3_a_1 x * C10_2 x + cert3_a_2 x * C10_1 x + cert3_a_3 x * C10_0 x + cert3_b_0 x * C10x_3 x + cert3_b_1 x * C10x_2 x + cert3_b_2 x * C10x_1 x + cert3_b_3 x * C10x_0 x + cert3_c_0 x * C10z_3 x + cert3_c_1 x * C10z_2 x + cert3_c_2 x * C10z_1 x + cert3_c_3 x * C10z_0 x = (467682507007751224128606830592 : ℂ) * x ^ 11 + (-210505180448214833387120099328 : ℂ) * x ^ 10 + (2191097928633505680980010074112 : ℂ) * x ^ 9 + (81097879488117819023376129196032 : ℂ) * x ^ 8 + (17099737857384219965648894164992 : ℂ) * x ^ 7 + (355099203218305494194261153808384 : ℂ) * x ^ 6 + (2700667873861407587340245123727360 : ℂ) * x ^ 5 + (-949332291425783039116290740453376 : ℂ) * x ^ 4 + (-1399382713409667107565761929936896 : ℂ) * x ^ 3 + (-252909126642361066775226120929280 : ℂ) * x ^ 2 := by
  unfold C10_0 C10_1 C10_2 C10_3 C10x_0 C10x_1 C10x_2 C10x_3 C10z_0 C10z_1 C10z_2 C10z_3 cert3_a_0 cert3_a_1 cert3_a_2 cert3_a_3 cert3_b_0 cert3_b_1 cert3_b_2 cert3_b_3 cert3_c_0 cert3_c_1 cert3_c_2 cert3_c_3; ring

private lemma cert3_coeff_4 (x : ℂ) : cert3_a_0 x * C10_4 x + cert3_a_1 x * C10_3 x + cert3_a_2 x * C10_2 x + cert3_a_3 x * C10_1 x + cert3_a_4 x * C10_0 x + cert3_b_0 x * C10x_4 x + cert3_b_1 x * C10x_3 x + cert3_b_2 x * C10x_2 x + cert3_b_3 x * C10x_1 x + cert3_b_4 x * C10x_0 x + cert3_c_0 x * C10z_4 x + cert3_c_1 x * C10z_3 x + cert3_c_2 x * C10z_2 x + cert3_c_3 x * C10z_1 x + cert3_c_4 x * C10z_0 x = (-233841253503875612064303415296 : ℂ) * x ^ 10 + (105252590224107416693560049664 : ℂ) * x ^ 9 + (-1095548964316752840490005037056 : ℂ) * x ^ 8 + (-40548939744058909511688064598016 : ℂ) * x ^ 7 + (-8549868928692109982824447082496 : ℂ) * x ^ 6 + (-177549601609152747097130576904192 : ℂ) * x ^ 5 + (-1350333936930703793670122561863680 : ℂ) * x ^ 4 + (474666145712891519558145370226688 : ℂ) * x ^ 3 + (-876740231725206282512086446637056 : ℂ) * x ^ 2 + (126454563321180533387613060464640 : ℂ) * x := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 cert3_a_0 cert3_a_1 cert3_a_2 cert3_a_3 cert3_a_4 cert3_b_0 cert3_b_1 cert3_b_2 cert3_b_3 cert3_b_4 cert3_c_0 cert3_c_1 cert3_c_2 cert3_c_3 cert3_c_4; ring

private lemma cert3_coeff_5 (x : ℂ) : cert3_a_0 x * C10_5 x + cert3_a_1 x * C10_4 x + cert3_a_2 x * C10_3 x + cert3_a_3 x * C10_2 x + cert3_a_4 x * C10_1 x + cert3_a_5 x * C10_0 x + cert3_b_0 x * C10x_5 x + cert3_b_1 x * C10x_4 x + cert3_b_2 x * C10x_3 x + cert3_b_3 x * C10x_2 x + cert3_b_4 x * C10x_1 x + cert3_b_5 x * C10x_0 x + cert3_c_0 x * C10z_5 x + cert3_c_1 x * C10z_4 x + cert3_c_2 x * C10z_3 x + cert3_c_3 x * C10z_2 x + cert3_c_4 x * C10z_1 x + cert3_c_5 x * C10z_0 x = (-467682507007751224128606830592 : ℂ) * x ^ 9 + (210505180448214833387120099328 : ℂ) * x ^ 8 + (-2191097928633505680980010074112 : ℂ) * x ^ 7 + (-81097879488117819023376129196032 : ℂ) * x ^ 6 + (-17099737857384219965648894164992 : ℂ) * x ^ 5 + (-355099203218305494194261153808384 : ℂ) * x ^ 4 + (-2700667873861407587340245123727360 : ℂ) * x ^ 3 + (949332291425783039116290740453376 : ℂ) * x ^ 2 + (1565322880612829195596811131158528 : ℂ) * x + (252909126642361066775226120929280 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 cert3_a_0 cert3_a_1 cert3_a_2 cert3_a_3 cert3_a_4 cert3_a_5 cert3_b_0 cert3_b_1 cert3_b_2 cert3_b_3 cert3_b_4 cert3_b_5 cert3_c_0 cert3_c_1 cert3_c_2 cert3_c_3 cert3_c_4 cert3_c_5; ring

private lemma cert3_coeff_6 (x : ℂ) : cert3_a_0 x * C10_6 x + cert3_a_1 x * C10_5 x + cert3_a_2 x * C10_4 x + cert3_a_3 x * C10_3 x + cert3_a_4 x * C10_2 x + cert3_a_5 x * C10_1 x + cert3_a_6 x * C10_0 x + cert3_b_0 x * C10x_6 x + cert3_b_1 x * C10x_5 x + cert3_b_2 x * C10x_4 x + cert3_b_3 x * C10x_3 x + cert3_b_4 x * C10x_2 x + cert3_b_5 x * C10x_1 x + cert3_b_6 x * C10x_0 x + cert3_c_0 x * C10z_6 x + cert3_c_1 x * C10z_5 x + cert3_c_2 x * C10z_4 x + cert3_c_3 x * C10z_3 x + cert3_c_4 x * C10z_2 x + cert3_c_5 x * C10z_1 x + cert3_c_6 x * C10z_0 x = (1327521337625296704248393609773056 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 cert3_a_0 cert3_a_1 cert3_a_2 cert3_a_3 cert3_a_4 cert3_a_5 cert3_a_6 cert3_b_0 cert3_b_1 cert3_b_2 cert3_b_3 cert3_b_4 cert3_b_5 cert3_b_6 cert3_c_0 cert3_c_1 cert3_c_2 cert3_c_3 cert3_c_4 cert3_c_5 cert3_c_6; ring

private lemma cert3_coeff_7 (x : ℂ) : cert3_a_0 x * C10_7 x + cert3_a_1 x * C10_6 x + cert3_a_2 x * C10_5 x + cert3_a_3 x * C10_4 x + cert3_a_4 x * C10_3 x + cert3_a_5 x * C10_2 x + cert3_a_6 x * C10_1 x + cert3_a_7 x * C10_0 x + cert3_b_0 x * C10x_7 x + cert3_b_1 x * C10x_6 x + cert3_b_2 x * C10x_5 x + cert3_b_3 x * C10x_4 x + cert3_b_4 x * C10x_3 x + cert3_b_5 x * C10x_2 x + cert3_b_6 x * C10x_1 x + cert3_b_7 x * C10x_0 x + cert3_c_0 x * C10z_7 x + cert3_c_1 x * C10z_6 x + cert3_c_2 x * C10z_5 x + cert3_c_3 x * C10z_4 x + cert3_c_4 x * C10z_3 x + cert3_c_5 x * C10z_2 x + cert3_c_6 x * C10z_1 x + cert3_c_7 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 cert3_a_0 cert3_a_1 cert3_a_2 cert3_a_3 cert3_a_4 cert3_a_5 cert3_a_6 cert3_a_7 cert3_b_0 cert3_b_1 cert3_b_2 cert3_b_3 cert3_b_4 cert3_b_5 cert3_b_6 cert3_b_7 cert3_c_0 cert3_c_1 cert3_c_2 cert3_c_3 cert3_c_4 cert3_c_5 cert3_c_6 cert3_c_7; ring

private lemma cert3_coeff_8 (x : ℂ) : cert3_a_0 x * C10_8 x + cert3_a_1 x * C10_7 x + cert3_a_2 x * C10_6 x + cert3_a_3 x * C10_5 x + cert3_a_4 x * C10_4 x + cert3_a_5 x * C10_3 x + cert3_a_6 x * C10_2 x + cert3_a_7 x * C10_1 x + cert3_a_8 x * C10_0 x + cert3_b_0 x * C10x_8 x + cert3_b_1 x * C10x_7 x + cert3_b_2 x * C10x_6 x + cert3_b_3 x * C10x_5 x + cert3_b_4 x * C10x_4 x + cert3_b_5 x * C10x_3 x + cert3_b_6 x * C10x_2 x + cert3_b_7 x * C10x_1 x + cert3_b_8 x * C10x_0 x + cert3_c_0 x * C10z_8 x + cert3_c_1 x * C10z_7 x + cert3_c_2 x * C10z_6 x + cert3_c_3 x * C10z_5 x + cert3_c_4 x * C10z_4 x + cert3_c_5 x * C10z_3 x + cert3_c_6 x * C10z_2 x + cert3_c_7 x * C10z_1 x + cert3_c_8 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 cert3_a_0 cert3_a_1 cert3_a_2 cert3_a_3 cert3_a_4 cert3_a_5 cert3_a_6 cert3_a_7 cert3_a_8 cert3_b_0 cert3_b_1 cert3_b_2 cert3_b_3 cert3_b_4 cert3_b_5 cert3_b_6 cert3_b_7 cert3_b_8 cert3_c_0 cert3_c_1 cert3_c_2 cert3_c_3 cert3_c_4 cert3_c_5 cert3_c_6 cert3_c_7 cert3_c_8; ring

private lemma cert3_coeff_9 (x : ℂ) : cert3_a_0 x * C10_9 x + cert3_a_1 x * C10_8 x + cert3_a_2 x * C10_7 x + cert3_a_3 x * C10_6 x + cert3_a_4 x * C10_5 x + cert3_a_5 x * C10_4 x + cert3_a_6 x * C10_3 x + cert3_a_7 x * C10_2 x + cert3_a_8 x * C10_1 x + cert3_a_9 x * C10_0 x + cert3_b_0 x * C10x_9 x + cert3_b_1 x * C10x_8 x + cert3_b_2 x * C10x_7 x + cert3_b_3 x * C10x_6 x + cert3_b_4 x * C10x_5 x + cert3_b_5 x * C10x_4 x + cert3_b_6 x * C10x_3 x + cert3_b_7 x * C10x_2 x + cert3_b_8 x * C10x_1 x + cert3_b_9 x * C10x_0 x + cert3_c_0 x * C10z_9 x + cert3_c_1 x * C10z_8 x + cert3_c_2 x * C10z_7 x + cert3_c_3 x * C10z_6 x + cert3_c_4 x * C10z_5 x + cert3_c_5 x * C10z_4 x + cert3_c_6 x * C10z_3 x + cert3_c_7 x * C10z_2 x + cert3_c_8 x * C10z_1 x + cert3_c_9 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_0 C10_1 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert3_a_0 cert3_a_1 cert3_a_2 cert3_a_3 cert3_a_4 cert3_a_5 cert3_a_6 cert3_a_7 cert3_a_8 cert3_a_9 cert3_b_0 cert3_b_1 cert3_b_2 cert3_b_3 cert3_b_4 cert3_b_5 cert3_b_6 cert3_b_7 cert3_b_8 cert3_b_9 cert3_c_0 cert3_c_1 cert3_c_2 cert3_c_3 cert3_c_4 cert3_c_5 cert3_c_6 cert3_c_7 cert3_c_8 cert3_c_9; ring

private lemma cert3_coeff_10 (x : ℂ) : cert3_a_0 x * C10_10 x + cert3_a_1 x * C10_9 x + cert3_a_2 x * C10_8 x + cert3_a_3 x * C10_7 x + cert3_a_4 x * C10_6 x + cert3_a_5 x * C10_5 x + cert3_a_6 x * C10_4 x + cert3_a_7 x * C10_3 x + cert3_a_8 x * C10_2 x + cert3_a_9 x * C10_1 x + cert3_a_10 x * C10_0 x + cert3_b_1 x * C10x_9 x + cert3_b_2 x * C10x_8 x + cert3_b_3 x * C10x_7 x + cert3_b_4 x * C10x_6 x + cert3_b_5 x * C10x_5 x + cert3_b_6 x * C10x_4 x + cert3_b_7 x * C10x_3 x + cert3_b_8 x * C10x_2 x + cert3_b_9 x * C10x_1 x + cert3_b_10 x * C10x_0 x + cert3_c_1 x * C10z_9 x + cert3_c_2 x * C10z_8 x + cert3_c_3 x * C10z_7 x + cert3_c_4 x * C10z_6 x + cert3_c_5 x * C10z_5 x + cert3_c_6 x * C10z_4 x + cert3_c_7 x * C10z_3 x + cert3_c_8 x * C10z_2 x + cert3_c_9 x * C10z_1 x + cert3_c_10 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_0 C10_1 C10_10 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_0 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert3_a_0 cert3_a_1 cert3_a_10 cert3_a_2 cert3_a_3 cert3_a_4 cert3_a_5 cert3_a_6 cert3_a_7 cert3_a_8 cert3_a_9 cert3_b_1 cert3_b_10 cert3_b_2 cert3_b_3 cert3_b_4 cert3_b_5 cert3_b_6 cert3_b_7 cert3_b_8 cert3_b_9 cert3_c_1 cert3_c_10 cert3_c_2 cert3_c_3 cert3_c_4 cert3_c_5 cert3_c_6 cert3_c_7 cert3_c_8 cert3_c_9; ring

private lemma cert3_coeff_11 (x : ℂ) : cert3_a_1 x * C10_10 x + cert3_a_2 x * C10_9 x + cert3_a_3 x * C10_8 x + cert3_a_4 x * C10_7 x + cert3_a_5 x * C10_6 x + cert3_a_6 x * C10_5 x + cert3_a_7 x * C10_4 x + cert3_a_8 x * C10_3 x + cert3_a_9 x * C10_2 x + cert3_a_10 x * C10_1 x + cert3_b_2 x * C10x_9 x + cert3_b_3 x * C10x_8 x + cert3_b_4 x * C10x_7 x + cert3_b_5 x * C10x_6 x + cert3_b_6 x * C10x_5 x + cert3_b_7 x * C10x_4 x + cert3_b_8 x * C10x_3 x + cert3_b_9 x * C10x_2 x + cert3_b_10 x * C10x_1 x + cert3_c_2 x * C10z_9 x + cert3_c_3 x * C10z_8 x + cert3_c_4 x * C10z_7 x + cert3_c_5 x * C10z_6 x + cert3_c_6 x * C10z_5 x + cert3_c_7 x * C10z_4 x + cert3_c_8 x * C10z_3 x + cert3_c_9 x * C10z_2 x + cert3_c_10 x * C10z_1 x + cert3_c_11 x * C10z_0 x = (0 : ℂ) := by
  unfold C10_1 C10_10 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_1 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_0 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert3_a_1 cert3_a_10 cert3_a_2 cert3_a_3 cert3_a_4 cert3_a_5 cert3_a_6 cert3_a_7 cert3_a_8 cert3_a_9 cert3_b_10 cert3_b_2 cert3_b_3 cert3_b_4 cert3_b_5 cert3_b_6 cert3_b_7 cert3_b_8 cert3_b_9 cert3_c_10 cert3_c_11 cert3_c_2 cert3_c_3 cert3_c_4 cert3_c_5 cert3_c_6 cert3_c_7 cert3_c_8 cert3_c_9; ring

private lemma cert3_coeff_12 (x : ℂ) : cert3_a_2 x * C10_10 x + cert3_a_3 x * C10_9 x + cert3_a_4 x * C10_8 x + cert3_a_5 x * C10_7 x + cert3_a_6 x * C10_6 x + cert3_a_7 x * C10_5 x + cert3_a_8 x * C10_4 x + cert3_a_9 x * C10_3 x + cert3_a_10 x * C10_2 x + cert3_b_3 x * C10x_9 x + cert3_b_4 x * C10x_8 x + cert3_b_5 x * C10x_7 x + cert3_b_6 x * C10x_6 x + cert3_b_7 x * C10x_5 x + cert3_b_8 x * C10x_4 x + cert3_b_9 x * C10x_3 x + cert3_b_10 x * C10x_2 x + cert3_c_3 x * C10z_9 x + cert3_c_4 x * C10z_8 x + cert3_c_5 x * C10z_7 x + cert3_c_6 x * C10z_6 x + cert3_c_7 x * C10z_5 x + cert3_c_8 x * C10z_4 x + cert3_c_9 x * C10z_3 x + cert3_c_10 x * C10z_2 x + cert3_c_11 x * C10z_1 x = (0 : ℂ) := by
  unfold C10_10 C10_2 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_2 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_1 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert3_a_10 cert3_a_2 cert3_a_3 cert3_a_4 cert3_a_5 cert3_a_6 cert3_a_7 cert3_a_8 cert3_a_9 cert3_b_10 cert3_b_3 cert3_b_4 cert3_b_5 cert3_b_6 cert3_b_7 cert3_b_8 cert3_b_9 cert3_c_10 cert3_c_11 cert3_c_3 cert3_c_4 cert3_c_5 cert3_c_6 cert3_c_7 cert3_c_8 cert3_c_9; ring

private lemma cert3_coeff_13 (x : ℂ) : cert3_a_3 x * C10_10 x + cert3_a_4 x * C10_9 x + cert3_a_5 x * C10_8 x + cert3_a_6 x * C10_7 x + cert3_a_7 x * C10_6 x + cert3_a_8 x * C10_5 x + cert3_a_9 x * C10_4 x + cert3_a_10 x * C10_3 x + cert3_b_4 x * C10x_9 x + cert3_b_5 x * C10x_8 x + cert3_b_6 x * C10x_7 x + cert3_b_7 x * C10x_6 x + cert3_b_8 x * C10x_5 x + cert3_b_9 x * C10x_4 x + cert3_b_10 x * C10x_3 x + cert3_c_4 x * C10z_9 x + cert3_c_5 x * C10z_8 x + cert3_c_6 x * C10z_7 x + cert3_c_7 x * C10z_6 x + cert3_c_8 x * C10z_5 x + cert3_c_9 x * C10z_4 x + cert3_c_10 x * C10z_3 x + cert3_c_11 x * C10z_2 x = (0 : ℂ) := by
  unfold C10_10 C10_3 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_3 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_2 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert3_a_10 cert3_a_3 cert3_a_4 cert3_a_5 cert3_a_6 cert3_a_7 cert3_a_8 cert3_a_9 cert3_b_10 cert3_b_4 cert3_b_5 cert3_b_6 cert3_b_7 cert3_b_8 cert3_b_9 cert3_c_10 cert3_c_11 cert3_c_4 cert3_c_5 cert3_c_6 cert3_c_7 cert3_c_8 cert3_c_9; ring

private lemma cert3_coeff_14 (x : ℂ) : cert3_a_4 x * C10_10 x + cert3_a_5 x * C10_9 x + cert3_a_6 x * C10_8 x + cert3_a_7 x * C10_7 x + cert3_a_8 x * C10_6 x + cert3_a_9 x * C10_5 x + cert3_a_10 x * C10_4 x + cert3_b_5 x * C10x_9 x + cert3_b_6 x * C10x_8 x + cert3_b_7 x * C10x_7 x + cert3_b_8 x * C10x_6 x + cert3_b_9 x * C10x_5 x + cert3_b_10 x * C10x_4 x + cert3_c_5 x * C10z_9 x + cert3_c_6 x * C10z_8 x + cert3_c_7 x * C10z_7 x + cert3_c_8 x * C10z_6 x + cert3_c_9 x * C10z_5 x + cert3_c_10 x * C10z_4 x + cert3_c_11 x * C10z_3 x = (0 : ℂ) := by
  unfold C10_10 C10_4 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_4 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_3 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert3_a_10 cert3_a_4 cert3_a_5 cert3_a_6 cert3_a_7 cert3_a_8 cert3_a_9 cert3_b_10 cert3_b_5 cert3_b_6 cert3_b_7 cert3_b_8 cert3_b_9 cert3_c_10 cert3_c_11 cert3_c_5 cert3_c_6 cert3_c_7 cert3_c_8 cert3_c_9; ring

private lemma cert3_coeff_15 (x : ℂ) : cert3_a_5 x * C10_10 x + cert3_a_6 x * C10_9 x + cert3_a_7 x * C10_8 x + cert3_a_8 x * C10_7 x + cert3_a_9 x * C10_6 x + cert3_a_10 x * C10_5 x + cert3_b_6 x * C10x_9 x + cert3_b_7 x * C10x_8 x + cert3_b_8 x * C10x_7 x + cert3_b_9 x * C10x_6 x + cert3_b_10 x * C10x_5 x + cert3_c_6 x * C10z_9 x + cert3_c_7 x * C10z_8 x + cert3_c_8 x * C10z_7 x + cert3_c_9 x * C10z_6 x + cert3_c_10 x * C10z_5 x + cert3_c_11 x * C10z_4 x = (0 : ℂ) := by
  unfold C10_10 C10_5 C10_6 C10_7 C10_8 C10_9 C10x_5 C10x_6 C10x_7 C10x_8 C10x_9 C10z_4 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert3_a_10 cert3_a_5 cert3_a_6 cert3_a_7 cert3_a_8 cert3_a_9 cert3_b_10 cert3_b_6 cert3_b_7 cert3_b_8 cert3_b_9 cert3_c_10 cert3_c_11 cert3_c_6 cert3_c_7 cert3_c_8 cert3_c_9; ring

private lemma cert3_coeff_16 (x : ℂ) : cert3_a_6 x * C10_10 x + cert3_a_7 x * C10_9 x + cert3_a_8 x * C10_8 x + cert3_a_9 x * C10_7 x + cert3_a_10 x * C10_6 x + cert3_b_7 x * C10x_9 x + cert3_b_8 x * C10x_8 x + cert3_b_9 x * C10x_7 x + cert3_b_10 x * C10x_6 x + cert3_c_7 x * C10z_9 x + cert3_c_8 x * C10z_8 x + cert3_c_9 x * C10z_7 x + cert3_c_10 x * C10z_6 x + cert3_c_11 x * C10z_5 x = (0 : ℂ) := by
  unfold C10_10 C10_6 C10_7 C10_8 C10_9 C10x_6 C10x_7 C10x_8 C10x_9 C10z_5 C10z_6 C10z_7 C10z_8 C10z_9 cert3_a_10 cert3_a_6 cert3_a_7 cert3_a_8 cert3_a_9 cert3_b_10 cert3_b_7 cert3_b_8 cert3_b_9 cert3_c_10 cert3_c_11 cert3_c_7 cert3_c_8 cert3_c_9; ring

private lemma cert3_coeff_17 (x : ℂ) : cert3_a_7 x * C10_10 x + cert3_a_8 x * C10_9 x + cert3_a_9 x * C10_8 x + cert3_a_10 x * C10_7 x + cert3_b_8 x * C10x_9 x + cert3_b_9 x * C10x_8 x + cert3_b_10 x * C10x_7 x + cert3_c_8 x * C10z_9 x + cert3_c_9 x * C10z_8 x + cert3_c_10 x * C10z_7 x + cert3_c_11 x * C10z_6 x = (0 : ℂ) := by
  unfold C10_10 C10_7 C10_8 C10_9 C10x_7 C10x_8 C10x_9 C10z_6 C10z_7 C10z_8 C10z_9 cert3_a_10 cert3_a_7 cert3_a_8 cert3_a_9 cert3_b_10 cert3_b_8 cert3_b_9 cert3_c_10 cert3_c_11 cert3_c_8 cert3_c_9; ring

private lemma cert3_coeff_18 (x : ℂ) : cert3_a_8 x * C10_10 x + cert3_a_9 x * C10_9 x + cert3_a_10 x * C10_8 x + cert3_b_9 x * C10x_9 x + cert3_b_10 x * C10x_8 x + cert3_c_9 x * C10z_9 x + cert3_c_10 x * C10z_8 x + cert3_c_11 x * C10z_7 x = (0 : ℂ) := by
  unfold C10_10 C10_8 C10_9 C10x_8 C10x_9 C10z_7 C10z_8 C10z_9 cert3_a_10 cert3_a_8 cert3_a_9 cert3_b_10 cert3_b_9 cert3_c_10 cert3_c_11 cert3_c_9; ring

private lemma cert3_coeff_19 (x : ℂ) : cert3_a_9 x * C10_10 x + cert3_a_10 x * C10_9 x + cert3_b_10 x * C10x_9 x + cert3_c_10 x * C10z_9 x + cert3_c_11 x * C10z_8 x = (0 : ℂ) := by
  unfold C10_10 C10_9 C10x_9 C10z_8 C10z_9 cert3_a_10 cert3_a_9 cert3_b_10 cert3_c_10 cert3_c_11; ring

private lemma cert3_coeff_20 (x : ℂ) : cert3_a_10 x * C10_10 x + cert3_c_11 x * C10z_9 x = (0 : ℂ) := by
  unfold C10_10 C10z_9 cert3_a_10 cert3_c_11; ring

private lemma cert3_rhs (x z : ℂ) :
    ((-14615078343992225754018963456 : ℂ) * x ^ 14 + (6578286889006713543347503104 : ℂ) * x ^ 13 + (-68471810269797052530625314816 : ℂ) * x ^ 12 + (-2534308734003681844480504037376 : ℂ) * x ^ 11 + (-534366808043256873926527942656 : ℂ) * x ^ 10 + (-11096850100572046693570661056512 : ℂ) * x ^ 9 + (-84395871058168987104382660116480 : ℂ) * x ^ 8 + (29666634107055719972384085639168 : ℂ) * x ^ 7 + (28173819118755651358519197696000 : ℂ) * x ^ 6 + (7903410207573783336725816279040 : ℂ) * x ^ 5) + ((-87690470063953354524113780736 : ℂ) * x ^ 13 + (39469721334040281260085018624 : ℂ) * x ^ 12 + (-410830861618782315183751888896 : ℂ) * x ^ 11 + (-15205852404022091066883024224256 : ℂ) * x ^ 10 + (-3206200848259541243559167655936 : ℂ) * x ^ 9 + (-66581100603432280161423966339072 : ℂ) * x ^ 8 + (-506375226349013922626295960698880 : ℂ) * x ^ 7 + (177999804642334319834304513835008 : ℂ) * x ^ 6 + (210527956513324430158877486481408 : ℂ) * x ^ 5 + (47420461245442700020354897674240 : ℂ) * x ^ 4) * z + ((175380940127906709048227561472 : ℂ) * x ^ 12 + (-78939442668080562520170037248 : ℂ) * x ^ 11 + (821661723237564630367503777792 : ℂ) * x ^ 10 + (30411704808044182133766048448512 : ℂ) * x ^ 9 + (6412401696519082487118335311872 : ℂ) * x ^ 8 + (133162201206864560322847932678144 : ℂ) * x ^ 7 + (1012750452698027845252591921397760 : ℂ) * x ^ 6 + (-355999609284668639668609027670016 : ℂ) * x ^ 5 + (-89175578620324684255656570519552 : ℂ) * x ^ 4 + (-94840922490885400040709795348480 : ℂ) * x ^ 3) * z ^ 2 + ((467682507007751224128606830592 : ℂ) * x ^ 11 + (-210505180448214833387120099328 : ℂ) * x ^ 10 + (2191097928633505680980010074112 : ℂ) * x ^ 9 + (81097879488117819023376129196032 : ℂ) * x ^ 8 + (17099737857384219965648894164992 : ℂ) * x ^ 7 + (355099203218305494194261153808384 : ℂ) * x ^ 6 + (2700667873861407587340245123727360 : ℂ) * x ^ 5 + (-949332291425783039116290740453376 : ℂ) * x ^ 4 + (-1399382713409667107565761929936896 : ℂ) * x ^ 3 + (-252909126642361066775226120929280 : ℂ) * x ^ 2) * z ^ 3 + ((-233841253503875612064303415296 : ℂ) * x ^ 10 + (105252590224107416693560049664 : ℂ) * x ^ 9 + (-1095548964316752840490005037056 : ℂ) * x ^ 8 + (-40548939744058909511688064598016 : ℂ) * x ^ 7 + (-8549868928692109982824447082496 : ℂ) * x ^ 6 + (-177549601609152747097130576904192 : ℂ) * x ^ 5 + (-1350333936930703793670122561863680 : ℂ) * x ^ 4 + (474666145712891519558145370226688 : ℂ) * x ^ 3 + (-876740231725206282512086446637056 : ℂ) * x ^ 2 + (126454563321180533387613060464640 : ℂ) * x) * z ^ 4 + ((-467682507007751224128606830592 : ℂ) * x ^ 9 + (210505180448214833387120099328 : ℂ) * x ^ 8 + (-2191097928633505680980010074112 : ℂ) * x ^ 7 + (-81097879488117819023376129196032 : ℂ) * x ^ 6 + (-17099737857384219965648894164992 : ℂ) * x ^ 5 + (-355099203218305494194261153808384 : ℂ) * x ^ 4 + (-2700667873861407587340245123727360 : ℂ) * x ^ 3 + (949332291425783039116290740453376 : ℂ) * x ^ 2 + (1565322880612829195596811131158528 : ℂ) * x + (252909126642361066775226120929280 : ℂ)) * z ^ 5 + ((1327521337625296704248393609773056 : ℂ)) * z ^ 6 = (225809655670970532175872 : ℂ) * (R5_hom x z * ((183716864 : ℂ) * z - Zext_num x)) := by
  unfold R5_hom Zext_num; ring

private lemma cert3_ideal (x z : ℂ) :
    cert3_a x z * C10 x z + cert3_b x z * C10_x x z + cert3_c x z * C10_z x z
      = (225809655670970532175872 : ℂ) * (R5_hom x z * ((183716864 : ℂ) * z - Zext_num x)) := by
  have hgroup : cert3_a x z * C10 x z + cert3_b x z * C10_x x z + cert3_c x z * C10_z x z
      = (cert3_a_0 x * C10_0 x + cert3_b_0 x * C10x_0 x + cert3_c_0 x * C10z_0 x) + (cert3_a_0 x * C10_1 x + cert3_a_1 x * C10_0 x + cert3_b_0 x * C10x_1 x + cert3_b_1 x * C10x_0 x + cert3_c_0 x * C10z_1 x + cert3_c_1 x * C10z_0 x) * z + (cert3_a_0 x * C10_2 x + cert3_a_1 x * C10_1 x + cert3_a_2 x * C10_0 x + cert3_b_0 x * C10x_2 x + cert3_b_1 x * C10x_1 x + cert3_b_2 x * C10x_0 x + cert3_c_0 x * C10z_2 x + cert3_c_1 x * C10z_1 x + cert3_c_2 x * C10z_0 x) * z ^ 2 + (cert3_a_0 x * C10_3 x + cert3_a_1 x * C10_2 x + cert3_a_2 x * C10_1 x + cert3_a_3 x * C10_0 x + cert3_b_0 x * C10x_3 x + cert3_b_1 x * C10x_2 x + cert3_b_2 x * C10x_1 x + cert3_b_3 x * C10x_0 x + cert3_c_0 x * C10z_3 x + cert3_c_1 x * C10z_2 x + cert3_c_2 x * C10z_1 x + cert3_c_3 x * C10z_0 x) * z ^ 3 + (cert3_a_0 x * C10_4 x + cert3_a_1 x * C10_3 x + cert3_a_2 x * C10_2 x + cert3_a_3 x * C10_1 x + cert3_a_4 x * C10_0 x + cert3_b_0 x * C10x_4 x + cert3_b_1 x * C10x_3 x + cert3_b_2 x * C10x_2 x + cert3_b_3 x * C10x_1 x + cert3_b_4 x * C10x_0 x + cert3_c_0 x * C10z_4 x + cert3_c_1 x * C10z_3 x + cert3_c_2 x * C10z_2 x + cert3_c_3 x * C10z_1 x + cert3_c_4 x * C10z_0 x) * z ^ 4 + (cert3_a_0 x * C10_5 x + cert3_a_1 x * C10_4 x + cert3_a_2 x * C10_3 x + cert3_a_3 x * C10_2 x + cert3_a_4 x * C10_1 x + cert3_a_5 x * C10_0 x + cert3_b_0 x * C10x_5 x + cert3_b_1 x * C10x_4 x + cert3_b_2 x * C10x_3 x + cert3_b_3 x * C10x_2 x + cert3_b_4 x * C10x_1 x + cert3_b_5 x * C10x_0 x + cert3_c_0 x * C10z_5 x + cert3_c_1 x * C10z_4 x + cert3_c_2 x * C10z_3 x + cert3_c_3 x * C10z_2 x + cert3_c_4 x * C10z_1 x + cert3_c_5 x * C10z_0 x) * z ^ 5 + (cert3_a_0 x * C10_6 x + cert3_a_1 x * C10_5 x + cert3_a_2 x * C10_4 x + cert3_a_3 x * C10_3 x + cert3_a_4 x * C10_2 x + cert3_a_5 x * C10_1 x + cert3_a_6 x * C10_0 x + cert3_b_0 x * C10x_6 x + cert3_b_1 x * C10x_5 x + cert3_b_2 x * C10x_4 x + cert3_b_3 x * C10x_3 x + cert3_b_4 x * C10x_2 x + cert3_b_5 x * C10x_1 x + cert3_b_6 x * C10x_0 x + cert3_c_0 x * C10z_6 x + cert3_c_1 x * C10z_5 x + cert3_c_2 x * C10z_4 x + cert3_c_3 x * C10z_3 x + cert3_c_4 x * C10z_2 x + cert3_c_5 x * C10z_1 x + cert3_c_6 x * C10z_0 x) * z ^ 6 + (cert3_a_0 x * C10_7 x + cert3_a_1 x * C10_6 x + cert3_a_2 x * C10_5 x + cert3_a_3 x * C10_4 x + cert3_a_4 x * C10_3 x + cert3_a_5 x * C10_2 x + cert3_a_6 x * C10_1 x + cert3_a_7 x * C10_0 x + cert3_b_0 x * C10x_7 x + cert3_b_1 x * C10x_6 x + cert3_b_2 x * C10x_5 x + cert3_b_3 x * C10x_4 x + cert3_b_4 x * C10x_3 x + cert3_b_5 x * C10x_2 x + cert3_b_6 x * C10x_1 x + cert3_b_7 x * C10x_0 x + cert3_c_0 x * C10z_7 x + cert3_c_1 x * C10z_6 x + cert3_c_2 x * C10z_5 x + cert3_c_3 x * C10z_4 x + cert3_c_4 x * C10z_3 x + cert3_c_5 x * C10z_2 x + cert3_c_6 x * C10z_1 x + cert3_c_7 x * C10z_0 x) * z ^ 7 + (cert3_a_0 x * C10_8 x + cert3_a_1 x * C10_7 x + cert3_a_2 x * C10_6 x + cert3_a_3 x * C10_5 x + cert3_a_4 x * C10_4 x + cert3_a_5 x * C10_3 x + cert3_a_6 x * C10_2 x + cert3_a_7 x * C10_1 x + cert3_a_8 x * C10_0 x + cert3_b_0 x * C10x_8 x + cert3_b_1 x * C10x_7 x + cert3_b_2 x * C10x_6 x + cert3_b_3 x * C10x_5 x + cert3_b_4 x * C10x_4 x + cert3_b_5 x * C10x_3 x + cert3_b_6 x * C10x_2 x + cert3_b_7 x * C10x_1 x + cert3_b_8 x * C10x_0 x + cert3_c_0 x * C10z_8 x + cert3_c_1 x * C10z_7 x + cert3_c_2 x * C10z_6 x + cert3_c_3 x * C10z_5 x + cert3_c_4 x * C10z_4 x + cert3_c_5 x * C10z_3 x + cert3_c_6 x * C10z_2 x + cert3_c_7 x * C10z_1 x + cert3_c_8 x * C10z_0 x) * z ^ 8 + (cert3_a_0 x * C10_9 x + cert3_a_1 x * C10_8 x + cert3_a_2 x * C10_7 x + cert3_a_3 x * C10_6 x + cert3_a_4 x * C10_5 x + cert3_a_5 x * C10_4 x + cert3_a_6 x * C10_3 x + cert3_a_7 x * C10_2 x + cert3_a_8 x * C10_1 x + cert3_a_9 x * C10_0 x + cert3_b_0 x * C10x_9 x + cert3_b_1 x * C10x_8 x + cert3_b_2 x * C10x_7 x + cert3_b_3 x * C10x_6 x + cert3_b_4 x * C10x_5 x + cert3_b_5 x * C10x_4 x + cert3_b_6 x * C10x_3 x + cert3_b_7 x * C10x_2 x + cert3_b_8 x * C10x_1 x + cert3_b_9 x * C10x_0 x + cert3_c_0 x * C10z_9 x + cert3_c_1 x * C10z_8 x + cert3_c_2 x * C10z_7 x + cert3_c_3 x * C10z_6 x + cert3_c_4 x * C10z_5 x + cert3_c_5 x * C10z_4 x + cert3_c_6 x * C10z_3 x + cert3_c_7 x * C10z_2 x + cert3_c_8 x * C10z_1 x + cert3_c_9 x * C10z_0 x) * z ^ 9 + (cert3_a_0 x * C10_10 x + cert3_a_1 x * C10_9 x + cert3_a_2 x * C10_8 x + cert3_a_3 x * C10_7 x + cert3_a_4 x * C10_6 x + cert3_a_5 x * C10_5 x + cert3_a_6 x * C10_4 x + cert3_a_7 x * C10_3 x + cert3_a_8 x * C10_2 x + cert3_a_9 x * C10_1 x + cert3_a_10 x * C10_0 x + cert3_b_1 x * C10x_9 x + cert3_b_2 x * C10x_8 x + cert3_b_3 x * C10x_7 x + cert3_b_4 x * C10x_6 x + cert3_b_5 x * C10x_5 x + cert3_b_6 x * C10x_4 x + cert3_b_7 x * C10x_3 x + cert3_b_8 x * C10x_2 x + cert3_b_9 x * C10x_1 x + cert3_b_10 x * C10x_0 x + cert3_c_1 x * C10z_9 x + cert3_c_2 x * C10z_8 x + cert3_c_3 x * C10z_7 x + cert3_c_4 x * C10z_6 x + cert3_c_5 x * C10z_5 x + cert3_c_6 x * C10z_4 x + cert3_c_7 x * C10z_3 x + cert3_c_8 x * C10z_2 x + cert3_c_9 x * C10z_1 x + cert3_c_10 x * C10z_0 x) * z ^ 10 + (cert3_a_1 x * C10_10 x + cert3_a_2 x * C10_9 x + cert3_a_3 x * C10_8 x + cert3_a_4 x * C10_7 x + cert3_a_5 x * C10_6 x + cert3_a_6 x * C10_5 x + cert3_a_7 x * C10_4 x + cert3_a_8 x * C10_3 x + cert3_a_9 x * C10_2 x + cert3_a_10 x * C10_1 x + cert3_b_2 x * C10x_9 x + cert3_b_3 x * C10x_8 x + cert3_b_4 x * C10x_7 x + cert3_b_5 x * C10x_6 x + cert3_b_6 x * C10x_5 x + cert3_b_7 x * C10x_4 x + cert3_b_8 x * C10x_3 x + cert3_b_9 x * C10x_2 x + cert3_b_10 x * C10x_1 x + cert3_c_2 x * C10z_9 x + cert3_c_3 x * C10z_8 x + cert3_c_4 x * C10z_7 x + cert3_c_5 x * C10z_6 x + cert3_c_6 x * C10z_5 x + cert3_c_7 x * C10z_4 x + cert3_c_8 x * C10z_3 x + cert3_c_9 x * C10z_2 x + cert3_c_10 x * C10z_1 x + cert3_c_11 x * C10z_0 x) * z ^ 11 + (cert3_a_2 x * C10_10 x + cert3_a_3 x * C10_9 x + cert3_a_4 x * C10_8 x + cert3_a_5 x * C10_7 x + cert3_a_6 x * C10_6 x + cert3_a_7 x * C10_5 x + cert3_a_8 x * C10_4 x + cert3_a_9 x * C10_3 x + cert3_a_10 x * C10_2 x + cert3_b_3 x * C10x_9 x + cert3_b_4 x * C10x_8 x + cert3_b_5 x * C10x_7 x + cert3_b_6 x * C10x_6 x + cert3_b_7 x * C10x_5 x + cert3_b_8 x * C10x_4 x + cert3_b_9 x * C10x_3 x + cert3_b_10 x * C10x_2 x + cert3_c_3 x * C10z_9 x + cert3_c_4 x * C10z_8 x + cert3_c_5 x * C10z_7 x + cert3_c_6 x * C10z_6 x + cert3_c_7 x * C10z_5 x + cert3_c_8 x * C10z_4 x + cert3_c_9 x * C10z_3 x + cert3_c_10 x * C10z_2 x + cert3_c_11 x * C10z_1 x) * z ^ 12 + (cert3_a_3 x * C10_10 x + cert3_a_4 x * C10_9 x + cert3_a_5 x * C10_8 x + cert3_a_6 x * C10_7 x + cert3_a_7 x * C10_6 x + cert3_a_8 x * C10_5 x + cert3_a_9 x * C10_4 x + cert3_a_10 x * C10_3 x + cert3_b_4 x * C10x_9 x + cert3_b_5 x * C10x_8 x + cert3_b_6 x * C10x_7 x + cert3_b_7 x * C10x_6 x + cert3_b_8 x * C10x_5 x + cert3_b_9 x * C10x_4 x + cert3_b_10 x * C10x_3 x + cert3_c_4 x * C10z_9 x + cert3_c_5 x * C10z_8 x + cert3_c_6 x * C10z_7 x + cert3_c_7 x * C10z_6 x + cert3_c_8 x * C10z_5 x + cert3_c_9 x * C10z_4 x + cert3_c_10 x * C10z_3 x + cert3_c_11 x * C10z_2 x) * z ^ 13 + (cert3_a_4 x * C10_10 x + cert3_a_5 x * C10_9 x + cert3_a_6 x * C10_8 x + cert3_a_7 x * C10_7 x + cert3_a_8 x * C10_6 x + cert3_a_9 x * C10_5 x + cert3_a_10 x * C10_4 x + cert3_b_5 x * C10x_9 x + cert3_b_6 x * C10x_8 x + cert3_b_7 x * C10x_7 x + cert3_b_8 x * C10x_6 x + cert3_b_9 x * C10x_5 x + cert3_b_10 x * C10x_4 x + cert3_c_5 x * C10z_9 x + cert3_c_6 x * C10z_8 x + cert3_c_7 x * C10z_7 x + cert3_c_8 x * C10z_6 x + cert3_c_9 x * C10z_5 x + cert3_c_10 x * C10z_4 x + cert3_c_11 x * C10z_3 x) * z ^ 14 + (cert3_a_5 x * C10_10 x + cert3_a_6 x * C10_9 x + cert3_a_7 x * C10_8 x + cert3_a_8 x * C10_7 x + cert3_a_9 x * C10_6 x + cert3_a_10 x * C10_5 x + cert3_b_6 x * C10x_9 x + cert3_b_7 x * C10x_8 x + cert3_b_8 x * C10x_7 x + cert3_b_9 x * C10x_6 x + cert3_b_10 x * C10x_5 x + cert3_c_6 x * C10z_9 x + cert3_c_7 x * C10z_8 x + cert3_c_8 x * C10z_7 x + cert3_c_9 x * C10z_6 x + cert3_c_10 x * C10z_5 x + cert3_c_11 x * C10z_4 x) * z ^ 15 + (cert3_a_6 x * C10_10 x + cert3_a_7 x * C10_9 x + cert3_a_8 x * C10_8 x + cert3_a_9 x * C10_7 x + cert3_a_10 x * C10_6 x + cert3_b_7 x * C10x_9 x + cert3_b_8 x * C10x_8 x + cert3_b_9 x * C10x_7 x + cert3_b_10 x * C10x_6 x + cert3_c_7 x * C10z_9 x + cert3_c_8 x * C10z_8 x + cert3_c_9 x * C10z_7 x + cert3_c_10 x * C10z_6 x + cert3_c_11 x * C10z_5 x) * z ^ 16 + (cert3_a_7 x * C10_10 x + cert3_a_8 x * C10_9 x + cert3_a_9 x * C10_8 x + cert3_a_10 x * C10_7 x + cert3_b_8 x * C10x_9 x + cert3_b_9 x * C10x_8 x + cert3_b_10 x * C10x_7 x + cert3_c_8 x * C10z_9 x + cert3_c_9 x * C10z_8 x + cert3_c_10 x * C10z_7 x + cert3_c_11 x * C10z_6 x) * z ^ 17 + (cert3_a_8 x * C10_10 x + cert3_a_9 x * C10_9 x + cert3_a_10 x * C10_8 x + cert3_b_9 x * C10x_9 x + cert3_b_10 x * C10x_8 x + cert3_c_9 x * C10z_9 x + cert3_c_10 x * C10z_8 x + cert3_c_11 x * C10z_7 x) * z ^ 18 + (cert3_a_9 x * C10_10 x + cert3_a_10 x * C10_9 x + cert3_b_10 x * C10x_9 x + cert3_c_10 x * C10z_9 x + cert3_c_11 x * C10z_8 x) * z ^ 19 + (cert3_a_10 x * C10_10 x + cert3_c_11 x * C10z_9 x) * z ^ 20 := by
    unfold cert3_a cert3_b cert3_c C10 C10_x C10x C10_z C10z; ring
  rw [hgroup, cert3_coeff_0, cert3_coeff_1, cert3_coeff_2, cert3_coeff_3, cert3_coeff_4, cert3_coeff_5, cert3_coeff_6, cert3_coeff_7, cert3_coeff_8, cert3_coeff_9, cert3_coeff_10, cert3_coeff_11, cert3_coeff_12, cert3_coeff_13, cert3_coeff_14, cert3_coeff_15, cert3_coeff_16, cert3_coeff_17, cert3_coeff_18, cert3_coeff_19, cert3_coeff_20, ← cert3_rhs]
  ring

/-! ### 5. Exact classification on `y = 0, w = 1` and global completeness in `ℙ³(ℂ)` -/

private lemma Q5_zero_of_R5_zero {x z : ℂ}
    (hS : S_aff x 0 z = 0) (hSz : Sz x 0 z = 0) (hR : R5_hom x z = 0) :
    Q5 (x ^ 2) z 1 = 0 := by
  have h1 : S_aff x 0 z = (x - z) * (R5_hom x z) ^ 2 + (2 * z + 1) * (Q5 (x ^ 2) z 1) ^ 2 := by
    unfold S_aff S11 P11 Re11 T11hom Q5 R5_hom; ring
  have h2 : Sz x 0 z = -(R5_hom x z) ^ 2 + 2 * (x - z) * R5_hom x z *
      (6 * x ^ 4 - 24 * x ^ 3 * z - 96 * x ^ 2 * z ^ 2 + 64 * x * z ^ 3 + 160 * z ^ 4)
      + 2 * (Q5 (x ^ 2) z 1) ^ 2 + 2 * (2 * z + 1) * Q5 (x ^ 2) z 1 * Q5_z (x ^ 2) z := by
    unfold Sz T11_z Q5_a Q5_z Q5 R5_hom; dsimp only; ring
  rw [hR] at h1 h2
  by_cases h2z : 2 * z + 1 = 0
  · rw [h2z] at h2
    have hq2 : 2 * (Q5 (x ^ 2) z 1) ^ 2 = 0 := by linear_combination hSz - h2
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq2).resolve_left (by norm_num))
  · have hq2 : (2 * z + 1) * (Q5 (x ^ 2) z 1) ^ 2 = 0 := by linear_combination hS - h1
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq2).resolve_left h2z)

private lemma mem_familyAPts_of_R5_Q5 {x z : ℂ} (hx0 : x ≠ 0)
    (hR : R5_hom x z = 0) (hQ : Q5 (x ^ 2) z 1 = 0) :
    (x, z) ∈ familyAPts := by
  set u := z / x
  have hz : z = u * x := (div_mul_cancel₀ z hx0).symm
  have hu : R5_eval u = 0 := by
    have hfac : R5_hom x (u * x) = x ^ 5 * R5_eval u := by unfold R5_hom R5_eval; ring
    rw [← hz, hR] at hfac
    exact (mul_eq_zero.mp hfac.symm).resolve_left (pow_ne_zero 5 hx0)
  have hxQ : (QuPoly u).eval x = 0 := by
    rw [QuPoly_eval, ← hz]; exact hQ
  have hR5_ne : R5Poly ≠ 0 := by
    intro h0; have := R5Poly_natDegree; rw [h0, Polynomial.natDegree_zero] at this; norm_num at this
  have hQu_ne : QuPoly u ≠ 0 := by
    intro h0; have := QuPoly_natDegree hu; rw [h0, Polynomial.natDegree_zero] at this; norm_num at this
  unfold familyAPts
  rw [Finset.mem_biUnion]
  refine ⟨u, ?_, ?_⟩
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hR5_ne, Polynomial.IsRoot.def, R5Poly_eval]
    exact hu
  · rw [Finset.mem_image]
    refine ⟨x, ?_, by rw [← hz]⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQu_ne, Polynomial.IsRoot.def]
    exact hxQ

theorem affine_y0_singular_mem_all39Orbits {x z : ℂ} (hx0 : x ≠ 0)
    (hS : S_aff x 0 z = 0) (hSx : Sx x 0 z = 0) (hSz : Sz x 0 z = 0) :
    (x, z) ∈ all39Orbits := by
  by_cases hL0 : x + z + 1 = 0
  · have hz : z = -x - 1 := by linear_combination hL0
    have hfac : Sx x 0 (-x - 1) = -11 * x * PL0_eval x * (-R5_hom x (-x - 1)) := by
      unfold Sx Re11_x T11_r Q5_a Q5_r Q5 PL0_eval R5_hom; dsimp only; ring
    rw [hz] at hSx
    rw [hSx] at hfac
    have hprod : PL0_eval x * (-R5_hom x (-x - 1)) = 0 := by
      have : (-11 * x) * (PL0_eval x * (-R5_hom x (-x - 1))) = 0 := by linear_combination -hfac
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hx0)
    rcases mul_eq_zero.mp hprod with hB | hRneg
    · unfold all39Orbits familyBPts
      rw [Finset.mem_union, Finset.mem_union]
      left; right
      rw [Finset.mem_image]
      have hPL0_ne : PL0Poly ≠ 0 := by
        intro h0; have := PL0Poly_natDegree; rw [h0, Polynomial.natDegree_zero] at this; norm_num at this
      refine ⟨x, ?_, by rw [← hz]⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPL0_ne, Polynomial.IsRoot.def, PL0Poly_eval]
      exact hB
    · have hR : R5_hom x z = 0 := by rw [hz]; linear_combination -hRneg
      have hQ : Q5 (x ^ 2) z 1 = 0 := Q5_zero_of_R5_zero hS hSz hR
      unfold all39Orbits
      rw [Finset.mem_union, Finset.mem_union]
      left; left
      exact mem_familyAPts_of_R5_Q5 hx0 hR hQ
  · have hC0 : C10 x z = 0 := by
      have h := S_y0_eq_L0_mul_C10 x z
      rw [hS] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hL0
    have hCx0 : C10_x x z = 0 := by
      have h := Sx_y0_eq_L0_C10 x z
      rw [hSx, hC0, zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hL0
    have hCz0 : C10_z x z = 0 := by
      have h := Sz_y0_eq_L0_C10 x z
      rw [hSz, hC0, zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hL0
    have hRP : R5_hom x z * Pext_eval x = 0 := by
      have hi := cert1_ideal x z
      rw [hC0, hCx0, hCz0, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left (by norm_num)
    by_cases hR : R5_hom x z = 0
    · have hQ : Q5 (x ^ 2) z 1 = 0 := Q5_zero_of_R5_zero hS hSz hR
      unfold all39Orbits
      rw [Finset.mem_union, Finset.mem_union]
      left; left
      exact mem_familyAPts_of_R5_Q5 hx0 hR hQ
    · have hP : Pext_eval x = 0 := (mul_eq_zero.mp hRP).resolve_left hR
      have hRZ : R5_hom x z * ((183716864 : ℂ) * z - Zext_num x) = 0 := by
        have hi := cert3_ideal x z
        rw [hC0, hCx0, hCz0, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_left (by norm_num)
      have hZ0 : (183716864 : ℂ) * z - Zext_num x = 0 := (mul_eq_zero.mp hRZ).resolve_left hR
      have hz_eq : z = Zext_eval x := by
        have hmul : (183716864 : ℂ) * (z - Zext_eval x) = 0 := by
          linear_combination hZ0 - Zext_eval_eq x
        have hdiff := (mul_eq_zero.mp hmul).resolve_left (by norm_num)
        linear_combination hdiff
      unfold all39Orbits familyCPts
      rw [Finset.mem_union]
      right
      rw [Finset.mem_image]
      have hPext_ne : PextPoly ≠ 0 := by
        intro h0; have := PextPoly_natDegree; rw [h0, Polynomial.natDegree_zero] at this; norm_num at this
      refine ⟨x, ?_, by rw [← hz_eq]⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPext_ne, Polynomial.IsRoot.def, PextPoly_eval]
      exact hP

private def negFin11 (k : Fin 11) : Fin 11 :=
  ⟨(11 - k.val) % 11, Nat.mod_lt _ (by omega)⟩

private lemma c11_negFin11 (k : Fin 11) : c11 (negFin11 k) = c11 k := by
  unfold c11 negFin11
  by_cases hk : k.val = 0
  · simp [hk]
  · have hlt : k.val < 11 := k.isLt
    have hmod : (11 - k.val) % 11 = 11 - k.val := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    have hcast : (2 * Real.pi * ((11 - k.val : ℕ) : ℂ) / 11 : ℂ)
        = 2 * Real.pi - 2 * Real.pi * (k.val : ℂ) / 11 := by
      have hsub : ((11 - k.val : ℕ) : ℂ) = 11 - (k.val : ℂ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub]; ring
    rw [hcast, Complex.cos_two_pi_sub]

private lemma s11_negFin11 (k : Fin 11) : s11 (negFin11 k) = -s11 k := by
  unfold s11 negFin11
  by_cases hk : k.val = 0
  · simp [hk]
  · have hlt : k.val < 11 := k.isLt
    have hmod : (11 - k.val) % 11 = 11 - k.val := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    have hcast : (2 * Real.pi * ((11 - k.val : ℕ) : ℂ) / 11 : ℂ)
        = 2 * Real.pi - 2 * Real.pi * (k.val : ℂ) / 11 := by
      have hsub : ((11 - k.val : ℕ) : ℂ) = 11 - (k.val : ℂ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub]; ring
    rw [hcast, Complex.sin_two_pi_sub]

/-- **Global Completeness Theorem (`ℙ³(ℂ)`):** A nonzero point `(x, y, z, w) ∈ ℂ⁴` is a
    projective singular point of `S11 = 0` if and only if it is a nonzero scalar multiple of
    one of the 430 ordinary double points in `all430Nodes`. -/
theorem proj_singular_iff_all430Nodes (x y z w : ℂ) :
    IsProjSingular x y z w ↔
      ∃ (c : ℂ), c ≠ 0 ∧ ∃ p ∈ all430Nodes, (x, y, z, w) = (c * p.1, c * p.2.1, c * p.2.2, c) := by
  constructor
  · intro hsing
    obtain ⟨k, hk⟩ := exists_rot11_y0_of_grad hsing.2.2.1 hsing.2.2.2.1
    have hrot := isProjSingular_rot k hsing
    rw [hk] at hrot
    set u := c11 k * x - s11 k * y
    have hw : w ≠ 0 := by
      intro hw0; rw [hw0] at hrot; exact not_projSingular_w0_y0 u z hrot
    have haff := isProjSingular_scale (inv_ne_zero hw) hrot
    simp only [mul_zero, inv_mul_cancel₀ hw] at haff
    set x' := w⁻¹ * u
    set z' := w⁻¹ * z
    have hS : S_aff x' 0 z' = 0 := haff.2.1
    have hSx : Sx x' 0 z' = 0 := by rw [← S11_x_w1]; exact haff.2.2.1
    have hSz : Sz x' 0 z' = 0 := by rw [← S11_z_w1]; exact haff.2.2.2.2.1
    have hcs := c11_sq_add_s11_sq k
    have hu_def : u = c11 k * x - s11 k * y := rfl
    have hx_rec : x = c11 k * u := by linear_combination -c11 k * hu_def + s11 k * hk - x * hcs
    have hy_rec : y = -s11 k * u := by linear_combination s11 k * hu_def + c11 k * hk - y * hcs
    by_cases hx'0 : x' = 0
    · rw [hx'0] at hS hSz
      have hz'1 : z' = -1 := zaxis_singular_eq hS hSz
      refine ⟨w, hw, (0, 0, -1), Finset.mem_insert_self _ _, ?_⟩
      have hu0 : u = 0 := by
        have : w * x' = u := mul_inv_cancel_left₀ hw u
        rw [hx'0, mul_zero] at this; exact this.symm
      have hx0 : x = 0 := by rw [hx_rec, hu0, mul_zero]
      have hy0 : y = 0 := by rw [hy_rec, hu0, mul_zero]
      have hz_eq : z = w * (-1) := by
        have : w * z' = z := mul_inv_cancel_left₀ hw z
        rw [hz'1] at this; exact this.symm
      simp only [Prod.mk.injEq, mul_zero]
      exact ⟨hx0, hy0, hz_eq, trivial⟩
    · have horb : (x', z') ∈ all39Orbits := affine_y0_singular_mem_all39Orbits hx'0 hS hSx hSz
      let k' := negFin11 k
      refine ⟨w, hw, rot11 k' (x', 0, z'), ?_, ?_⟩
      · unfold all430Nodes offAxis429Nodes
        rw [Finset.mem_insert]
        right
        rw [Finset.mem_image]
        exact ⟨(k', (x', z')), Finset.mem_product.mpr ⟨Finset.mem_univ _, horb⟩, rfl⟩
      · unfold rot11
        simp only [k', c11_negFin11, s11_negFin11, mul_zero, sub_zero, add_zero, Prod.mk.injEq]
        have hu_eq : w * x' = u := mul_inv_cancel_left₀ hw u
        have hz_eq : w * z' = z := mul_inv_cancel_left₀ hw z
        refine ⟨?_, ?_, hz_eq.symm, trivial⟩
        · rw [hx_rec, ← hu_eq]; ring
        · rw [hy_rec, ← hu_eq]; ring
  · rintro ⟨c, hc, p, hp, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    have hA1 : IsA1Node p := by
      unfold all430Nodes at hp
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · exact axial_isA1Node
      · unfold offAxis429Nodes at hp
        rw [Finset.mem_image] at hp
        rcases hp with ⟨⟨k, ⟨x0, z0⟩⟩, hmem, rfl⟩
        simp only [Finset.mem_product, Finset.mem_univ, true_and] at hmem
        exact isA1Node_rot k (all39Orbits_spec hmem).2
    simpa [mul_one] using isProjSingular_scale hc (isProjSingular_of_isA1Node hA1)

/-- **Combined Exactness Theorem (`μ(11) ≥ 430`):**
    The explicit degree-11 integer surface `S11(x, y, z, w) = 0` in `ℙ³(ℂ)` is purely nodal
    with **exact** node count 430: it has 430 distinct `A_1` ordinary double points in `ℂ³`,
    and zero other singularities anywhere in `ℙ³(ℂ)`. -/
theorem undecic_exact_430_A1_nodes :
    ∃ pts : Finset (ℂ × ℂ × ℂ), pts.card = 430 ∧
      (∀ p ∈ pts, IsA1Node p) ∧
      (∀ x y z w : ℂ, IsProjSingular x y z w ↔
        ∃ c : ℂ, c ≠ 0 ∧ ∃ p ∈ pts, (x, y, z, w) = (c * p.1, c * p.2.1, c * p.2.2, c)) := by
  refine ⟨all430Nodes, ?_, ?_, proj_singular_iff_all430Nodes⟩
  · unfold all430Nodes
    have hnotmem : (0, 0, -1) ∉ offAxis429Nodes := by
      unfold offAxis429Nodes
      rw [Finset.mem_image]
      rintro ⟨⟨k, ⟨x, z⟩⟩, hmem, heq⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and] at hmem
      exact rot11_y0_ne_axial k (all39Orbits_spec hmem).1 heq
    rw [Finset.card_insert_of_notMem hnotmem, offAxis429Nodes_card]
  · intro p hp
    unfold all430Nodes at hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact axial_isA1Node
    · unfold offAxis429Nodes at hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨⟨k, ⟨x0, z0⟩⟩, hmem, rfl⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and] at hmem
      exact isA1Node_rot k (all39Orbits_spec hmem).2

end Undecic430
