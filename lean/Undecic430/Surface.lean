import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The 430-Nodal Degree-11 Algebraic Surface (`S11`)

This module defines the homogeneous degree-11 integer polynomial
`S11(x, y, z, w) = P11(x, y, z) + (2z + w) * Q5(x^2 + y^2, z, w)^2`
and establishes:
1. Homogeneity of degree 11 (`S11_homog`).
2. Exact calculus partial derivatives (`Sx, Sy, Sz`) and second partial derivatives
   (`Sxx, Sxy, Sxz, Syy, Syz, Szz`) linked to `S_aff(x, y, z) = S11(x, y, z, 1)` via `HasDerivAt`.
3. Definition of an ordinary double point (`IsA1Node`: `S = Sx = Sy = Sz = 0 ∧ detHess ≠ 0`).
4. Rotational `C_11`-invariance of `S_aff`, `∇S_aff`, `detHess`, and `IsA1Node` via the chain rule.
5. Orbit injectivity for points on `y = 0` with `x ≠ 0` (`rot11_y0_injective`).
6. The axial `A_1` node at `(0, 0, -1)` (`axial_isA1Node`).
-/

namespace Undecic430

open Complex

/-- Real part of `(x + I * y)^11` as a polynomial in `(x, y)`. -/
def Re11 (x y : ℂ) : ℂ :=
  x ^ 11 - 55 * x ^ 9 * y ^ 2 + 330 * x ^ 7 * y ^ 4 - 462 * x ^ 5 * y ^ 6
    + 165 * x ^ 3 * y ^ 8 - 11 * x * y ^ 10

/-- Homogenized Chebyshev polynomial `r^11 * T_11(z / r)` as a polynomial in `r2 = x^2 + y^2` and `z`. -/
def T11hom (r2 z : ℂ) : ℂ :=
  1024 * z ^ 11 - 2816 * z ^ 9 * r2 + 2816 * z ^ 7 * r2 ^ 2
    - 1232 * z ^ 5 * r2 ^ 3 + 220 * z ^ 3 * r2 ^ 4 - 11 * z * r2 ^ 5

/-- The `D_11`-symmetric arrangement of 11 planes through the origin. -/
def P11 (x y z : ℂ) : ℂ :=
  Re11 x y - T11hom (x ^ 2 + y ^ 2) z

/-- The degree-5 rotationally symmetric polynomial `Q5(x^2 + y^2, z, w)`. -/
def Q5 (r2 z w : ℂ) : ℂ :=
  -11 * (z - w) * r2 ^ 2
    + 44 * (z ^ 3 - 2 * z * w ^ 2 - w ^ 3) * r2
    - 16 * (2 * z ^ 5 + 5 * z ^ 4 * w - 6 * z ^ 3 * w ^ 2
            - 14 * z ^ 2 * w ^ 3 - 9 * z * w ^ 4 - 2 * w ^ 5)

/-- The homogeneous degree-11 nodal surface `S11(x, y, z, w) = 0`. -/
def S11 (x y z w : ℂ) : ℂ :=
  P11 x y z + (2 * z + w) * (Q5 (x ^ 2 + y ^ 2) z w) ^ 2

theorem S11_homog (t x y z w : ℂ) :
    S11 (t * x) (t * y) (t * z) (t * w) = t ^ 11 * S11 x y z w := by
  unfold S11 P11 Re11 T11hom Q5
  ring

/-- Affine chart `w = 1` of the undecic surface `S11`. -/
def S_aff (x y z : ℂ) : ℂ := S11 x y z 1

-- Explicit derivatives of building blocks
def Re11_x (x y : ℂ) : ℂ :=
  11 * x ^ 10 - 495 * x ^ 8 * y ^ 2 + 2310 * x ^ 6 * y ^ 4
    - 2310 * x ^ 4 * y ^ 6 + 495 * x ^ 2 * y ^ 8 - 11 * y ^ 10

def Re11_y (x y : ℂ) : ℂ :=
  -110 * x ^ 9 * y + 1320 * x ^ 7 * y ^ 3 - 2772 * x ^ 5 * y ^ 5
    + 1320 * x ^ 3 * y ^ 7 - 110 * x * y ^ 9

def Re11_xx (x y : ℂ) : ℂ :=
  110 * x ^ 9 - 3960 * x ^ 7 * y ^ 2 + 13860 * x ^ 5 * y ^ 4
    - 9240 * x ^ 3 * y ^ 6 + 990 * x * y ^ 8

def Re11_xy (x y : ℂ) : ℂ :=
  -990 * x ^ 8 * y + 9240 * x ^ 6 * y ^ 3 - 13860 * x ^ 4 * y ^ 5
    + 3960 * x ^ 2 * y ^ 7 - 110 * y ^ 9

def Re11_yy (x y : ℂ) : ℂ :=
  -110 * x ^ 9 + 3960 * x ^ 7 * y ^ 2 - 13860 * x ^ 5 * y ^ 4
    + 9240 * x ^ 3 * y ^ 6 - 990 * x * y ^ 8

def T11_r (r2 z : ℂ) : ℂ :=
  -2816 * z ^ 9 + 5632 * z ^ 7 * r2 - 3696 * z ^ 5 * r2 ^ 2
    + 880 * z ^ 3 * r2 ^ 3 - 55 * z * r2 ^ 4

def T11_z (r2 z : ℂ) : ℂ :=
  11264 * z ^ 10 - 25344 * z ^ 8 * r2 + 19712 * z ^ 6 * r2 ^ 2
    - 6160 * z ^ 4 * r2 ^ 3 + 660 * z ^ 2 * r2 ^ 4 - 11 * r2 ^ 5

def T11_rr (r2 z : ℂ) : ℂ :=
  5632 * z ^ 7 - 7392 * z ^ 5 * r2 + 2640 * z ^ 3 * r2 ^ 2 - 220 * z * r2 ^ 3

def T11_rz (r2 z : ℂ) : ℂ :=
  -25344 * z ^ 8 + 39424 * z ^ 6 * r2 - 18480 * z ^ 4 * r2 ^ 2
    + 2640 * z ^ 2 * r2 ^ 3 - 55 * r2 ^ 4

def T11_zz (r2 z : ℂ) : ℂ :=
  112640 * z ^ 9 - 202752 * z ^ 7 * r2 + 118272 * z ^ 5 * r2 ^ 2
    - 24640 * z ^ 3 * r2 ^ 3 + 1320 * z * r2 ^ 4

def Q5_a (r2 z : ℂ) : ℂ := Q5 r2 z 1

def Q5_r (r2 z : ℂ) : ℂ :=
  -22 * (z - 1) * r2 + 44 * (z ^ 3 - 2 * z - 1)

def Q5_z (r2 z : ℂ) : ℂ :=
  -11 * r2 ^ 2 + 44 * (3 * z ^ 2 - 2) * r2
    - 16 * (10 * z ^ 4 + 20 * z ^ 3 - 18 * z ^ 2 - 28 * z - 9)

def Q5_rr (_r2 z : ℂ) : ℂ := -22 * (z - 1)

def Q5_rz (r2 z : ℂ) : ℂ := -22 * r2 + 44 * (3 * z ^ 2 - 2)

def Q5_zz (r2 z : ℂ) : ℂ :=
  264 * z * r2 - 16 * (40 * z ^ 3 + 60 * z ^ 2 - 36 * z - 28)

/-- First partial derivatives of `S_aff`. -/
def Sx (x y z : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2
  Re11_x x y - 2 * x * T11_r r2 z + 4 * x * (2 * z + 1) * Q5_a r2 z * Q5_r r2 z

def Sy (x y z : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2
  Re11_y x y - 2 * y * T11_r r2 z + 4 * y * (2 * z + 1) * Q5_a r2 z * Q5_r r2 z

def Sz (x y z : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2;
  (-T11_z r2 z) + 2 * (Q5_a r2 z) ^ 2 + 2 * (2 * z + 1) * Q5_a r2 z * Q5_z r2 z

/-- Second partial derivatives (Hessian entries) of `S_aff`. -/
def Sxx (x y z : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2;
  Re11_xx x y - 2 * T11_r r2 z - 4 * x ^ 2 * T11_rr r2 z
    + 4 * (2 * z + 1) * Q5_a r2 z * Q5_r r2 z
    + 8 * x ^ 2 * (2 * z + 1) * ((Q5_r r2 z) ^ 2 + Q5_a r2 z * Q5_rr r2 z)

def Sxy (x y z : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2;
  Re11_xy x y - 4 * x * y * T11_rr r2 z
    + 8 * x * y * (2 * z + 1) * ((Q5_r r2 z) ^ 2 + Q5_a r2 z * Q5_rr r2 z)

def Sxz (x y z : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2;
  (-2 * x * T11_rz r2 z)
    + 8 * x * Q5_a r2 z * Q5_r r2 z
    + 4 * x * (2 * z + 1) * (Q5_z r2 z * Q5_r r2 z + Q5_a r2 z * Q5_rz r2 z)

def Syy (x y z : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2;
  Re11_yy x y - 2 * T11_r r2 z - 4 * y ^ 2 * T11_rr r2 z
    + 4 * (2 * z + 1) * Q5_a r2 z * Q5_r r2 z
    + 8 * y ^ 2 * (2 * z + 1) * ((Q5_r r2 z) ^ 2 + Q5_a r2 z * Q5_rr r2 z)

def Syz (x y z : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2;
  (-2 * y * T11_rz r2 z)
    + 8 * y * Q5_a r2 z * Q5_r r2 z
    + 4 * y * (2 * z + 1) * (Q5_z r2 z * Q5_r r2 z + Q5_a r2 z * Q5_rz r2 z)

def Szz (x y z : ℂ) : ℂ :=
  let r2 := x ^ 2 + y ^ 2;
  (-T11_zz r2 z)
    + 8 * Q5_a r2 z * Q5_z r2 z
    + 2 * (2 * z + 1) * ((Q5_z r2 z) ^ 2 + Q5_a r2 z * Q5_zz r2 z)

/-- Determinant of the 3×3 Hessian matrix of `S_aff`. -/
def detHess (x y z : ℂ) : ℂ :=
  Sxx x y z * (Syy x y z * Szz x y z - (Syz x y z) ^ 2)
    - Sxy x y z * (Sxy x y z * Szz x y z - Sxz x y z * Syz x y z)
    + Sxz x y z * (Sxy x y z * Syz x y z - Sxz x y z * Syy x y z)

-- Modular `HasDerivAt` for building blocks (instant, zero large expansion!)
private lemma hasDerivAt_poly_helper {f : ℂ → ℂ} {x d : ℂ}
    (h : HasDerivAt f d x) {d' : ℂ} (heq : d = d') : HasDerivAt f d' x :=
  heq ▸ h

private lemma hasDerivAt_r2_x (x y : ℂ) : HasDerivAt (fun t => t ^ 2 + y ^ 2) (2 * x) x := by
  refine hasDerivAt_poly_helper (((hasDerivAt_id' x).fun_pow 2).fun_add (hasDerivAt_const x (y ^ 2))) (by ring)

private lemma hasDerivAt_r2_y (x y : ℂ) : HasDerivAt (fun t => x ^ 2 + t ^ 2) (2 * y) y := by
  refine hasDerivAt_poly_helper ((hasDerivAt_const y (x ^ 2)).fun_add ((hasDerivAt_id' y).fun_pow 2)) (by ring)

macro "deriv_step" : tactic =>
  `(tactic|
    (apply hasDerivAt_poly_helper
     · repeat' first
         | with_reducible exact hasDerivAt_id' _
         | with_reducible exact hasDerivAt_const _ _
         | with_reducible apply HasDerivAt.fun_add
         | with_reducible apply HasDerivAt.fun_sub
         | with_reducible apply HasDerivAt.fun_neg
         | with_reducible apply HasDerivAt.fun_pow
         | with_reducible apply HasDerivAt.fun_mul
     · ring))

private lemma hd_Re11_x (x y : ℂ) : HasDerivAt (fun t => Re11 t y) (Re11_x x y) x := by
  unfold Re11 Re11_x; deriv_step
private lemma hd_Re11_y (x y : ℂ) : HasDerivAt (fun t => Re11 x t) (Re11_y x y) y := by
  unfold Re11 Re11_y; deriv_step
private lemma hd_Re11_xx (x y : ℂ) : HasDerivAt (fun t => Re11_x t y) (Re11_xx x y) x := by
  unfold Re11_x Re11_xx; deriv_step
private lemma hd_Re11_xy (x y : ℂ) : HasDerivAt (fun t => Re11_x x t) (Re11_xy x y) y := by
  unfold Re11_x Re11_xy; deriv_step
private lemma hd_Re11_yy (x y : ℂ) : HasDerivAt (fun t => Re11_y x t) (Re11_yy x y) y := by
  unfold Re11_y Re11_yy; deriv_step

private lemma hd_T11_r (r z : ℂ) : HasDerivAt (fun t => T11hom t z) (T11_r r z) r := by
  unfold T11hom T11_r; deriv_step
private lemma hd_T11_z (r z : ℂ) : HasDerivAt (fun t => T11hom r t) (T11_z r z) z := by
  unfold T11hom T11_z; deriv_step
private lemma hd_T11_rr (r z : ℂ) : HasDerivAt (fun t => T11_r t z) (T11_rr r z) r := by
  unfold T11_r T11_rr; deriv_step
private lemma hd_T11_rz (r z : ℂ) : HasDerivAt (fun t => T11_r r t) (T11_rz r z) z := by
  unfold T11_r T11_rz; deriv_step
private lemma hd_T11_zz (r z : ℂ) : HasDerivAt (fun t => T11_z r t) (T11_zz r z) z := by
  unfold T11_z T11_zz; deriv_step

private lemma hd_Q5_r (r z : ℂ) : HasDerivAt (fun t => Q5_a t z) (Q5_r r z) r := by
  unfold Q5_a Q5 Q5_r; deriv_step
private lemma hd_Q5_z (r z : ℂ) : HasDerivAt (fun t => Q5_a r t) (Q5_z r z) z := by
  unfold Q5_a Q5 Q5_z; deriv_step
private lemma hd_Q5_rr (r z : ℂ) : HasDerivAt (fun t => Q5_r t z) (Q5_rr r z) r := by
  unfold Q5_r Q5_rr; deriv_step
private lemma hd_Q5_rz (r z : ℂ) : HasDerivAt (fun t => Q5_r r t) (Q5_rz r z) z := by
  unfold Q5_r Q5_rz; deriv_step
private lemma hd_Q5_zz (r z : ℂ) : HasDerivAt (fun t => Q5_z r t) (Q5_zz r z) z := by
  unfold Q5_z Q5_zz; deriv_step

private lemma hasDerivAt_lin (a b z : ℂ) : HasDerivAt (fun t => a * t + b) a z :=
  hasDerivAt_poly_helper (((hasDerivAt_const z a).fun_mul (hasDerivAt_id' z)).fun_add (hasDerivAt_const z b)) (by ring)

private lemma comp_hd {f g : ℂ → ℂ} {x f' g' : ℂ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun t => f (g t)) (f' * g') x :=
  HasDerivAt.comp x hf hg

theorem hasDerivAt_S_x (x y z : ℂ) : HasDerivAt (fun t => S_aff t y z) (Sx x y z) x := by
  have hfn : (fun t => S_aff t y z) = fun t => Re11 t y - T11hom (t ^ 2 + y ^ 2) z + (2 * z + 1) * (Q5_a (t ^ 2 + y ^ 2) z) ^ 2 := rfl
  rw [hfn]
  have h1 := hd_Re11_x x y
  have h2 := comp_hd (hasDerivAt_r2_x x y) (hd_T11_r (x ^ 2 + y ^ 2) z)
  have h3 := comp_hd (hasDerivAt_r2_x x y) (hd_Q5_r (x ^ 2 + y ^ 2) z)
  have h4 := (hasDerivAt_const x (2 * z + 1)).fun_mul (h3.fun_pow 2)
  refine hasDerivAt_poly_helper ((h1.fun_sub h2).fun_add h4) ?_
  unfold Sx; dsimp only; ring

theorem hasDerivAt_S_y (x y z : ℂ) : HasDerivAt (fun t => S_aff x t z) (Sy x y z) y := by
  have hfn : (fun t => S_aff x t z) = fun t => Re11 x t - T11hom (x ^ 2 + t ^ 2) z + (2 * z + 1) * (Q5_a (x ^ 2 + t ^ 2) z) ^ 2 := rfl
  rw [hfn]
  have h1 := hd_Re11_y x y
  have h2 := comp_hd (hasDerivAt_r2_y x y) (hd_T11_r (x ^ 2 + y ^ 2) z)
  have h3 := comp_hd (hasDerivAt_r2_y x y) (hd_Q5_r (x ^ 2 + y ^ 2) z)
  have h4 := (hasDerivAt_const y (2 * z + 1)).fun_mul (h3.fun_pow 2)
  refine hasDerivAt_poly_helper ((h1.fun_sub h2).fun_add h4) ?_
  unfold Sy; dsimp only; ring

theorem hasDerivAt_S_z (x y z : ℂ) : HasDerivAt (fun t => S_aff x y t) (Sz x y z) z := by
  have hfn : (fun t => S_aff x y t) = fun t => Re11 x y - T11hom (x ^ 2 + y ^ 2) t + (2 * t + 1) * (Q5_a (x ^ 2 + y ^ 2) t) ^ 2 := rfl
  rw [hfn]
  have h1 := hasDerivAt_const z (Re11 x y)
  have h2 := hd_T11_z (x ^ 2 + y ^ 2) z
  have hL := hasDerivAt_lin 2 1 z
  have h3 := hd_Q5_z (x ^ 2 + y ^ 2) z
  have h4 := hL.fun_mul (h3.fun_pow 2)
  refine hasDerivAt_poly_helper ((h1.fun_sub h2).fun_add h4) ?_
  unfold Sz; dsimp only; ring

theorem hasDerivAt_Sx_x (x y z : ℂ) : HasDerivAt (fun t => Sx t y z) (Sxx x y z) x := by
  have hfn : (fun t => Sx t y z) = fun t => Re11_x t y - 2 * t * T11_r (t ^ 2 + y ^ 2) z + 4 * t * (2 * z + 1) * Q5_a (t ^ 2 + y ^ 2) z * Q5_r (t ^ 2 + y ^ 2) z := rfl
  rw [hfn]
  have h1 := hd_Re11_xx x y
  have h2 := ((hasDerivAt_const x (2 : ℂ)).fun_mul (hasDerivAt_id' x)).fun_mul
    (comp_hd (hasDerivAt_r2_x x y) (hd_T11_rr (x ^ 2 + y ^ 2) z))
  have h3 := ((((hasDerivAt_const x (4 : ℂ)).fun_mul (hasDerivAt_id' x)).fun_mul (hasDerivAt_const x (2 * z + 1))).fun_mul
    (comp_hd (hasDerivAt_r2_x x y) (hd_Q5_r (x ^ 2 + y ^ 2) z))).fun_mul
    (comp_hd (hasDerivAt_r2_x x y) (hd_Q5_rr (x ^ 2 + y ^ 2) z))
  refine hasDerivAt_poly_helper ((h1.fun_sub h2).fun_add h3) ?_
  unfold Sxx; dsimp only; ring

theorem hasDerivAt_Sx_y (x y z : ℂ) : HasDerivAt (fun t => Sx x t z) (Sxy x y z) y := by
  have hfn : (fun t => Sx x t z) = fun t => Re11_x x t - 2 * x * T11_r (x ^ 2 + t ^ 2) z + 4 * x * (2 * z + 1) * Q5_a (x ^ 2 + t ^ 2) z * Q5_r (x ^ 2 + t ^ 2) z := rfl
  rw [hfn]
  have h1 := hd_Re11_xy x y
  have h2 := (hasDerivAt_const y (2 * x)).fun_mul (comp_hd (hasDerivAt_r2_y x y) (hd_T11_rr (x ^ 2 + y ^ 2) z))
  have h3 := ((hasDerivAt_const y (4 * x * (2 * z + 1))).fun_mul
    (comp_hd (hasDerivAt_r2_y x y) (hd_Q5_r (x ^ 2 + y ^ 2) z))).fun_mul
    (comp_hd (hasDerivAt_r2_y x y) (hd_Q5_rr (x ^ 2 + y ^ 2) z))
  refine hasDerivAt_poly_helper ((h1.fun_sub h2).fun_add h3) ?_
  unfold Sxy; dsimp only; ring

theorem hasDerivAt_Sx_z (x y z : ℂ) : HasDerivAt (fun t => Sx x y t) (Sxz x y z) z := by
  have hfn : (fun t => Sx x y t) = fun t => Re11_x x y - 2 * x * T11_r (x ^ 2 + y ^ 2) t + 4 * x * (2 * t + 1) * Q5_a (x ^ 2 + y ^ 2) t * Q5_r (x ^ 2 + y ^ 2) t := rfl
  rw [hfn]
  have h1 := hasDerivAt_const z (Re11_x x y)
  have h2 := (hasDerivAt_const z (2 * x)).fun_mul (hd_T11_rz (x ^ 2 + y ^ 2) z)
  have hL : HasDerivAt (fun t => 4 * x * (2 * t + 1)) (8 * x) z :=
    hasDerivAt_poly_helper ((hasDerivAt_const z (4 * x)).fun_mul (hasDerivAt_lin 2 1 z)) (by ring)
  have h3 := (hL.fun_mul (hd_Q5_z (x ^ 2 + y ^ 2) z)).fun_mul (hd_Q5_rz (x ^ 2 + y ^ 2) z)
  refine hasDerivAt_poly_helper ((h1.fun_sub h2).fun_add h3) ?_
  unfold Sxz; dsimp only; ring

theorem hasDerivAt_Sy_y (x y z : ℂ) : HasDerivAt (fun t => Sy x t z) (Syy x y z) y := by
  have hfn : (fun t => Sy x t z) = fun t => Re11_y x t - 2 * t * T11_r (x ^ 2 + t ^ 2) z + 4 * t * (2 * z + 1) * Q5_a (x ^ 2 + t ^ 2) z * Q5_r (x ^ 2 + t ^ 2) z := rfl
  rw [hfn]
  have h1 := hd_Re11_yy x y
  have h2 := ((hasDerivAt_const y (2 : ℂ)).fun_mul (hasDerivAt_id' y)).fun_mul
    (comp_hd (hasDerivAt_r2_y x y) (hd_T11_rr (x ^ 2 + y ^ 2) z))
  have h3 := ((((hasDerivAt_const y (4 : ℂ)).fun_mul (hasDerivAt_id' y)).fun_mul (hasDerivAt_const y (2 * z + 1))).fun_mul
    (comp_hd (hasDerivAt_r2_y x y) (hd_Q5_r (x ^ 2 + y ^ 2) z))).fun_mul
    (comp_hd (hasDerivAt_r2_y x y) (hd_Q5_rr (x ^ 2 + y ^ 2) z))
  refine hasDerivAt_poly_helper ((h1.fun_sub h2).fun_add h3) ?_
  unfold Syy; dsimp only; ring

theorem hasDerivAt_Sy_z (x y z : ℂ) : HasDerivAt (fun t => Sy x y t) (Syz x y z) z := by
  have hfn : (fun t => Sy x y t) = fun t => Re11_y x y - 2 * y * T11_r (x ^ 2 + y ^ 2) t + 4 * y * (2 * t + 1) * Q5_a (x ^ 2 + y ^ 2) t * Q5_r (x ^ 2 + y ^ 2) t := rfl
  rw [hfn]
  have h1 := hasDerivAt_const z (Re11_y x y)
  have h2 := (hasDerivAt_const z (2 * y)).fun_mul (hd_T11_rz (x ^ 2 + y ^ 2) z)
  have hL : HasDerivAt (fun t => 4 * y * (2 * t + 1)) (8 * y) z :=
    hasDerivAt_poly_helper ((hasDerivAt_const z (4 * y)).fun_mul (hasDerivAt_lin 2 1 z)) (by ring)
  have h3 := (hL.fun_mul (hd_Q5_z (x ^ 2 + y ^ 2) z)).fun_mul (hd_Q5_rz (x ^ 2 + y ^ 2) z)
  refine hasDerivAt_poly_helper ((h1.fun_sub h2).fun_add h3) ?_
  unfold Syz; dsimp only; ring

theorem hasDerivAt_Sz_z (x y z : ℂ) : HasDerivAt (fun t => Sz x y t) (Szz x y z) z := by
  have hfn : (fun t => Sz x y t) = fun t => (-T11_z (x ^ 2 + y ^ 2) t) + 2 * (Q5_a (x ^ 2 + y ^ 2) t) ^ 2 + 2 * (2 * t + 1) * Q5_a (x ^ 2 + y ^ 2) t * Q5_z (x ^ 2 + y ^ 2) t := rfl
  rw [hfn]
  have h1 := (hd_T11_zz (x ^ 2 + y ^ 2) z).fun_neg
  have h2 := (hasDerivAt_const z (2 : ℂ)).fun_mul ((hd_Q5_z (x ^ 2 + y ^ 2) z).fun_pow 2)
  have hL : HasDerivAt (fun t => 2 * (2 * t + 1)) 4 z :=
    hasDerivAt_poly_helper ((hasDerivAt_const z (2 : ℂ)).fun_mul (hasDerivAt_lin 2 1 z)) (by ring)
  have h3 := (hL.fun_mul (hd_Q5_z (x ^ 2 + y ^ 2) z)).fun_mul (hd_Q5_zz (x ^ 2 + y ^ 2) z)
  refine hasDerivAt_poly_helper ((h1.fun_add h2).fun_add h3) ?_
  unfold Szz; dsimp only; ring

/-- An ordinary double point (`A_1` node) of `S_aff` in `ℂ³`. -/
def IsA1Node (p : ℂ × ℂ × ℂ) : Prop :=
  let (x, y, z) := p
  S_aff x y z = 0 ∧ Sx x y z = 0 ∧ Sy x y z = 0 ∧ Sz x y z = 0 ∧ detHess x y z ≠ 0

/-- Simplification on the reflection plane `y = 0`: `Sy = Sxy = Syz = 0`. -/
lemma Sy_y0 (x z : ℂ) : Sy x 0 z = 0 := by
  unfold Sy Re11_y; dsimp only; ring

lemma Sxy_y0 (x z : ℂ) : Sxy x 0 z = 0 := by
  unfold Sxy Re11_xy; dsimp only; ring

lemma Syz_y0 (x z : ℂ) : Syz x 0 z = 0 := by
  unfold Syz; dsimp only; ring

lemma detHess_y0 (x z : ℂ) :
    detHess x 0 z = Syy x 0 z * (Sxx x 0 z * Szz x 0 z - (Sxz x 0 z) ^ 2) := by
  unfold detHess
  rw [Sxy_y0, Syz_y0]
  ring

/-- Criterion for `(x, 0, z)` to be an `A_1` node. -/
lemma isA1Node_of_y0 {x z : ℂ}
    (hS : S_aff x 0 z = 0) (hSx : Sx x 0 z = 0) (hSz : Sz x 0 z = 0)
    (hSyy : Syy x 0 z ≠ 0) (hH2d : Sxx x 0 z * Szz x 0 z - (Sxz x 0 z) ^ 2 ≠ 0) :
    IsA1Node (x, 0, z) := by
  refine ⟨hS, hSx, Sy_y0 x z, hSz, ?_⟩
  rw [detHess_y0]
  exact mul_ne_zero hSyy hH2d

/-! ### `C_11` Rotational Symmetry -/

noncomputable def c11 (k : Fin 11) : ℂ := Complex.cos (2 * Real.pi * (k : ℕ) / 11)
noncomputable def s11 (k : Fin 11) : ℂ := Complex.sin (2 * Real.pi * (k : ℕ) / 11)

noncomputable def rot11 (k : Fin 11) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let (x, y, z) := p
  (c11 k * x - s11 k * y, s11 k * x + c11 k * y, z)

lemma c11_sq_add_s11_sq (k : Fin 11) : (c11 k) ^ 2 + (s11 k) ^ 2 = 1 := by
  unfold c11 s11
  exact Complex.cos_sq_add_sin_sq _

lemma cis11_pow (k : Fin 11) : (c11 k + I * s11 k) ^ 11 = 1 := by
  unfold c11 s11
  rw [mul_comm I, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]
  have h : ((11 : ℕ) : ℂ) * (2 * Real.pi * (k : ℕ) / 11 * I) = (k : ℕ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_nat_mul_two_pi_mul_I (k : ℕ)

lemma cis11_conj_pow (k : Fin 11) : (c11 k - I * s11 k) ^ 11 = 1 := by
  have h1 : (c11 k + I * s11 k) * (c11 k - I * s11 k) = 1 := by
    have hcs := c11_sq_add_s11_sq k
    linear_combination hcs - (s11 k) ^ 2 * I_sq
  have h2 : ((c11 k + I * s11 k) * (c11 k - I * s11 k)) ^ 11 = 1 := by rw [h1, one_pow]
  rw [mul_pow, cis11_pow, one_mul] at h2
  exact h2

private lemma I_even_pows :
    I ^ 2 = -1 ∧ I ^ 4 = 1 ∧ I ^ 6 = -1 ∧ I ^ 8 = 1 ∧ I ^ 10 = -1 := by
  have h2 : I ^ 2 = -1 := I_sq
  refine ⟨h2, ?_, ?_, ?_, ?_⟩
  · calc I ^ 4 = (I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h2]; norm_num
  · calc I ^ 6 = (I ^ 2) ^ 3 := by ring
      _ = -1 := by rw [h2]; norm_num
  · calc I ^ 8 = (I ^ 2) ^ 4 := by ring
      _ = 1 := by rw [h2]; norm_num
  · calc I ^ 10 = (I ^ 2) ^ 5 := by ring
      _ = -1 := by rw [h2]; norm_num

private lemma I_odd_pows :
    I ^ 3 = -I ∧ I ^ 5 = I ∧ I ^ 7 = -I ∧ I ^ 9 = I := by
  obtain ⟨h2, h4, h6, h8, _⟩ := I_even_pows
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc I ^ 3 = I ^ 2 * I := by ring
      _ = -I := by rw [h2]; ring
  · calc I ^ 5 = I ^ 4 * I := by ring
      _ = I := by rw [h4]; ring
  · calc I ^ 7 = I ^ 6 * I := by ring
      _ = -I := by rw [h6]; ring
  · calc I ^ 9 = I ^ 8 * I := by ring
      _ = I := by rw [h8]; ring

lemma two_mul_Re11 (x y : ℂ) :
    2 * Re11 x y = (x + I * y) ^ 11 + (x - I * y) ^ 11 := by
  unfold Re11
  obtain ⟨h2, h4, h6, h8, h10⟩ := I_even_pows
  ring_nf
  simp only [h2, h4, h6, h8, h10]
  ring

lemma Re11_rot (k : Fin 11) (x y : ℂ) :
    Re11 (c11 k * x - s11 k * y) (s11 k * x + c11 k * y) = Re11 x y := by
  have h : 2 * Re11 (c11 k * x - s11 k * y) (s11 k * x + c11 k * y) = 2 * Re11 x y := by
    rw [two_mul_Re11, two_mul_Re11]
    have hp : (c11 k * x - s11 k * y) + I * (s11 k * x + c11 k * y)
        = (c11 k + I * s11 k) * (x + I * y) := by
      have := I_sq; linear_combination -s11 k * y * this
    have hm : (c11 k * x - s11 k * y) - I * (s11 k * x + c11 k * y)
        = (c11 k - I * s11 k) * (x - I * y) := by
      have := I_sq; linear_combination -s11 k * y * this
    rw [hp, hm, mul_pow, mul_pow, cis11_pow, cis11_conj_pow, one_mul, one_mul]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h

lemma r2_rot (k : Fin 11) (x y : ℂ) :
    (c11 k * x - s11 k * y) ^ 2 + (s11 k * x + c11 k * y) ^ 2 = x ^ 2 + y ^ 2 := by
  have hcs := c11_sq_add_s11_sq k
  linear_combination (x ^ 2 + y ^ 2) * hcs

lemma S_aff_rot (k : Fin 11) (x y z : ℂ) :
    S_aff (c11 k * x - s11 k * y) (s11 k * x + c11 k * y) z = S_aff x y z := by
  unfold S_aff S11 P11
  rw [Re11_rot, r2_rot]

-- Algebraic rotational identities for Re11 derivatives (via (x ± I*y)^10 and (x ± I*y)^9)
private lemma Re11_derivs_rot (k : Fin 11) (x y : ℂ) :
    let u := c11 k * x - s11 k * y
    let v := s11 k * x + c11 k * y
    (c11 k * Re11_x u v + s11 k * Re11_y u v = Re11_x x y) ∧
    (-s11 k * Re11_x u v + c11 k * Re11_y u v = Re11_y x y) := by
  intro u v
  have h1 : ∀ a b : ℂ, Re11_x a b - I * Re11_y a b = 11 * (a + I * b) ^ 10 := by
    intro a b; unfold Re11_x Re11_y
    obtain ⟨h2, h4, h6, h8, h10⟩ := I_even_pows
    obtain ⟨h3, h5, h7, h9⟩ := I_odd_pows
    ring_nf; simp only [h2, h3, h4, h5, h6, h7, h8, h9, h10]; ring
  have h2 : ∀ a b : ℂ, Re11_x a b + I * Re11_y a b = 11 * (a - I * b) ^ 10 := by
    intro a b; unfold Re11_x Re11_y
    obtain ⟨h2, h4, h6, h8, h10⟩ := I_even_pows
    obtain ⟨h3, h5, h7, h9⟩ := I_odd_pows
    ring_nf; simp only [h2, h3, h4, h5, h6, h7, h8, h9, h10]; ring
  have hcs := c11_sq_add_s11_sq k
  have hp : u + I * v = (c11 k + I * s11 k) * (x + I * y) := by
    dsimp [u, v]; linear_combination -s11 k * y * I_sq
  have hm : u - I * v = (c11 k - I * s11 k) * (x - I * y) := by
    dsimp [u, v]; linear_combination -s11 k * y * I_sq
  have hpowp : (c11 k + I * s11 k) ^ 10 * (c11 k + I * s11 k) = 1 := by
    rw [← pow_succ, cis11_pow]
  have hpowm : (c11 k - I * s11 k) ^ 10 * (c11 k - I * s11 k) = 1 := by
    rw [← pow_succ, cis11_conj_pow]
  have e1 : (c11 k + I * s11 k) * (Re11_x u v - I * Re11_y u v) = Re11_x x y - I * Re11_y x y := by
    rw [h1, h1, hp, mul_pow]
    calc (c11 k + I * s11 k) * (11 * ((c11 k + I * s11 k) ^ 10 * (x + I * y) ^ 10))
        = 11 * ((c11 k + I * s11 k) ^ 10 * (c11 k + I * s11 k)) * (x + I * y) ^ 10 := by ring
      _ = 11 * (x + I * y) ^ 10 := by rw [hpowp, mul_one]
  have e2 : (c11 k - I * s11 k) * (Re11_x u v + I * Re11_y u v) = Re11_x x y + I * Re11_y x y := by
    rw [h2, h2, hm, mul_pow]
    calc (c11 k - I * s11 k) * (11 * ((c11 k - I * s11 k) ^ 10 * (x - I * y) ^ 10))
        = 11 * ((c11 k - I * s11 k) ^ 10 * (c11 k - I * s11 k)) * (x - I * y) ^ 10 := by ring
      _ = 11 * (x - I * y) ^ 10 := by rw [hpowm, mul_one]
  constructor
  · have hsum : (c11 k + I * s11 k) * (Re11_x u v - I * Re11_y u v)
        + (c11 k - I * s11 k) * (Re11_x u v + I * Re11_y u v)
        = (Re11_x x y - I * Re11_y x y) + (Re11_x x y + I * Re11_y x y) := by rw [e1, e2]
    have hsimp : (c11 k + I * s11 k) * (Re11_x u v - I * Re11_y u v)
        + (c11 k - I * s11 k) * (Re11_x u v + I * Re11_y u v)
        = 2 * (c11 k * Re11_x u v + s11 k * Re11_y u v) := by
      linear_combination -2 * s11 k * Re11_y u v * I_sq
    rw [hsimp] at hsum
    linear_combination hsum / 2
  · have hdiff : (c11 k - I * s11 k) * (Re11_x u v + I * Re11_y u v)
        - (c11 k + I * s11 k) * (Re11_x u v - I * Re11_y u v)
        = (Re11_x x y + I * Re11_y x y) - (Re11_x x y - I * Re11_y x y) := by rw [e1, e2]
    have hsimp : (c11 k - I * s11 k) * (Re11_x u v + I * Re11_y u v)
        - (c11 k + I * s11 k) * (Re11_x u v - I * Re11_y u v)
        = 2 * I * (-s11 k * Re11_x u v + c11 k * Re11_y u v) := by ring
    rw [hsimp] at hdiff
    have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
    apply mul_left_cancel₀ h2I
    linear_combination hdiff

private lemma Re11_hess_rot (k : Fin 11) (x y : ℂ) :
    let u := c11 k * x - s11 k * y
    let v := s11 k * x + c11 k * y
    (c11 k ^ 2 * Re11_xx u v + 2 * c11 k * s11 k * Re11_xy u v + s11 k ^ 2 * Re11_yy u v = Re11_xx x y) ∧
    (-c11 k * s11 k * Re11_xx u v + (c11 k ^ 2 - s11 k ^ 2) * Re11_xy u v + c11 k * s11 k * Re11_yy u v = Re11_xy x y) ∧
    (s11 k ^ 2 * Re11_xx u v - 2 * c11 k * s11 k * Re11_xy u v + c11 k ^ 2 * Re11_yy u v = Re11_yy x y) := by
  intro u v
  have h1 : ∀ a b : ℂ, Re11_xx a b - I * Re11_xy a b = 110 * (a + I * b) ^ 9 := by
    intro a b; unfold Re11_xx Re11_xy
    obtain ⟨h2, h4, h6, h8, _⟩ := I_even_pows
    obtain ⟨h3, h5, h7, h9⟩ := I_odd_pows
    ring_nf; simp only [h2, h3, h4, h5, h6, h7, h8, h9]; ring
  have h2 : ∀ a b : ℂ, Re11_xx a b + I * Re11_xy a b = 110 * (a - I * b) ^ 9 := by
    intro a b; unfold Re11_xx Re11_xy
    obtain ⟨h2, h4, h6, h8, _⟩ := I_even_pows
    obtain ⟨h3, h5, h7, h9⟩ := I_odd_pows
    ring_nf; simp only [h2, h3, h4, h5, h6, h7, h8, h9]; ring
  have hharm : ∀ a b : ℂ, Re11_yy a b = -Re11_xx a b := by
    intro a b; unfold Re11_xx Re11_yy; ring
  have hp : u + I * v = (c11 k + I * s11 k) * (x + I * y) := by
    dsimp [u, v]; linear_combination -s11 k * y * I_sq
  have hm : u - I * v = (c11 k - I * s11 k) * (x - I * y) := by
    dsimp [u, v]; linear_combination -s11 k * y * I_sq
  have hpowp : (c11 k + I * s11 k) ^ 9 * (c11 k + I * s11 k) ^ 2 = 1 := by
    rw [← pow_add, cis11_pow]
  have hpowm : (c11 k - I * s11 k) ^ 9 * (c11 k - I * s11 k) ^ 2 = 1 := by
    rw [← pow_add, cis11_conj_pow]
  have e1 : (c11 k + I * s11 k) ^ 2 * (Re11_xx u v - I * Re11_xy u v) = Re11_xx x y - I * Re11_xy x y := by
    rw [h1, h1, hp, mul_pow]
    calc (c11 k + I * s11 k) ^ 2 * (110 * ((c11 k + I * s11 k) ^ 9 * (x + I * y) ^ 9))
        = 110 * ((c11 k + I * s11 k) ^ 9 * (c11 k + I * s11 k) ^ 2) * (x + I * y) ^ 9 := by ring
      _ = 110 * (x + I * y) ^ 9 := by rw [hpowp, mul_one]
  have e2 : (c11 k - I * s11 k) ^ 2 * (Re11_xx u v + I * Re11_xy u v) = Re11_xx x y + I * Re11_xy x y := by
    rw [h2, h2, hm, mul_pow]
    calc (c11 k - I * s11 k) ^ 2 * (110 * ((c11 k - I * s11 k) ^ 9 * (x - I * y) ^ 9))
        = 110 * ((c11 k - I * s11 k) ^ 9 * (c11 k - I * s11 k) ^ 2) * (x - I * y) ^ 9 := by ring
      _ = 110 * (x - I * y) ^ 9 := by rw [hpowm, mul_one]
  have hx1 : (c11 k ^ 2 - s11 k ^ 2) * Re11_xx u v + 2 * c11 k * s11 k * Re11_xy u v = Re11_xx x y := by
    have hsum := congrArg₂ (· + ·) e1 e2
    have hsimp : (c11 k + I * s11 k) ^ 2 * (Re11_xx u v - I * Re11_xy u v)
        + (c11 k - I * s11 k) ^ 2 * (Re11_xx u v + I * Re11_xy u v)
        = 2 * ((c11 k ^ 2 - s11 k ^ 2) * Re11_xx u v + 2 * c11 k * s11 k * Re11_xy u v) := by
      ring_nf; simp [I_sq]; ring
    rw [hsimp] at hsum; linear_combination hsum / 2
  have hxy1 : -2 * c11 k * s11 k * Re11_xx u v + (c11 k ^ 2 - s11 k ^ 2) * Re11_xy u v = Re11_xy x y := by
    have hdiff := congrArg₂ (· - ·) e2 e1
    have hsimp : (c11 k - I * s11 k) ^ 2 * (Re11_xx u v + I * Re11_xy u v)
        - (c11 k + I * s11 k) ^ 2 * (Re11_xx u v - I * Re11_xy u v)
        = 2 * I * (-2 * c11 k * s11 k * Re11_xx u v + (c11 k ^ 2 - s11 k ^ 2) * Re11_xy u v) := by
      obtain ⟨h3, _, _, _⟩ := I_odd_pows
      ring_nf; simp only [h3]; ring
    rw [hsimp] at hdiff
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) I_ne_zero)
    linear_combination hdiff
  rw [hharm u v, hharm x y]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hx1
  · linear_combination hxy1
  · linear_combination -hx1

theorem grad_rot (k : Fin 11) (x y z : ℂ) :
    let u := c11 k * x - s11 k * y
    let v := s11 k * x + c11 k * y
    (c11 k * Sx u v z + s11 k * Sy u v z = Sx x y z) ∧
    (-s11 k * Sx u v z + c11 k * Sy u v z = Sy x y z) ∧
    (Sz u v z = Sz x y z) := by
  intro u v
  have hr := r2_rot k x y
  have hcs := c11_sq_add_s11_sq k
  obtain ⟨hrx, hry⟩ := Re11_derivs_rot k x y
  refine ⟨?_, ?_, ?_⟩
  · unfold Sx Sy; dsimp only; rw [hr]
    linear_combination hrx + (-2 * x * T11_r (x ^ 2 + y ^ 2) z
      + 4 * x * (2 * z + 1) * Q5_a (x ^ 2 + y ^ 2) z * Q5_r (x ^ 2 + y ^ 2) z) * hcs
  · unfold Sx Sy; dsimp only; rw [hr]
    linear_combination hry + (-2 * y * T11_r (x ^ 2 + y ^ 2) z
      + 4 * y * (2 * z + 1) * Q5_a (x ^ 2 + y ^ 2) z * Q5_r (x ^ 2 + y ^ 2) z) * hcs
  · unfold Sz; dsimp only; rw [hr]

theorem detHess_rot (k : Fin 11) (x y z : ℂ) :
    detHess (c11 k * x - s11 k * y) (s11 k * x + c11 k * y) z = detHess x y z := by
  set u := c11 k * x - s11 k * y
  set v := s11 k * x + c11 k * y
  have hr := r2_rot k x y
  have hcs := c11_sq_add_s11_sq k
  obtain ⟨hxx, hxy, hyy⟩ := Re11_hess_rot k x y
  have e_xx : c11 k ^ 2 * Sxx u v z + 2 * c11 k * s11 k * Sxy u v z + s11 k ^ 2 * Syy u v z = Sxx x y z := by
    unfold Sxx Sxy Syy; dsimp only; rw [hr]
    linear_combination hxx
      + (-2 * T11_r (x ^ 2 + y ^ 2) z + 4 * (2 * z + 1) * Q5_a (x ^ 2 + y ^ 2) z * Q5_r (x ^ 2 + y ^ 2) z) * hcs
      + (-4 * x ^ 2 * T11_rr (x ^ 2 + y ^ 2) z + 8 * x ^ 2 * (2 * z + 1) *
          ((Q5_r (x ^ 2 + y ^ 2) z) ^ 2 + Q5_a (x ^ 2 + y ^ 2) z * Q5_rr (x ^ 2 + y ^ 2) z)) * (c11 k ^ 2 + s11 k ^ 2 + 1) * hcs
  have e_xy : -c11 k * s11 k * Sxx u v z + (c11 k ^ 2 - s11 k ^ 2) * Sxy u v z + c11 k * s11 k * Syy u v z = Sxy x y z := by
    unfold Sxx Sxy Syy; dsimp only; rw [hr]
    linear_combination hxy
      + (-4 * x * y * T11_rr (x ^ 2 + y ^ 2) z + 8 * x * y * (2 * z + 1) *
          ((Q5_r (x ^ 2 + y ^ 2) z) ^ 2 + Q5_a (x ^ 2 + y ^ 2) z * Q5_rr (x ^ 2 + y ^ 2) z)) * (c11 k ^ 2 + s11 k ^ 2 + 1) * hcs
  have e_yy : s11 k ^ 2 * Sxx u v z - 2 * c11 k * s11 k * Sxy u v z + c11 k ^ 2 * Syy u v z = Syy x y z := by
    unfold Sxx Sxy Syy; dsimp only; rw [hr]
    linear_combination hyy
      + (-2 * T11_r (x ^ 2 + y ^ 2) z + 4 * (2 * z + 1) * Q5_a (x ^ 2 + y ^ 2) z * Q5_r (x ^ 2 + y ^ 2) z) * hcs
      + (-4 * y ^ 2 * T11_rr (x ^ 2 + y ^ 2) z + 8 * y ^ 2 * (2 * z + 1) *
          ((Q5_r (x ^ 2 + y ^ 2) z) ^ 2 + Q5_a (x ^ 2 + y ^ 2) z * Q5_rr (x ^ 2 + y ^ 2) z)) * (c11 k ^ 2 + s11 k ^ 2 + 1) * hcs
  have e_xz : c11 k * Sxz u v z + s11 k * Syz u v z = Sxz x y z := by
    unfold Sxz Syz; dsimp only; rw [hr]
    linear_combination (-2 * x * T11_rz (x ^ 2 + y ^ 2) z + 8 * x * Q5_a (x ^ 2 + y ^ 2) z * Q5_r (x ^ 2 + y ^ 2) z
      + 4 * x * (2 * z + 1) * (Q5_z (x ^ 2 + y ^ 2) z * Q5_r (x ^ 2 + y ^ 2) z + Q5_a (x ^ 2 + y ^ 2) z * Q5_rz (x ^ 2 + y ^ 2) z)) * hcs
  have e_yz : -s11 k * Sxz u v z + c11 k * Syz u v z = Syz x y z := by
    unfold Sxz Syz; dsimp only; rw [hr]
    linear_combination (-2 * y * T11_rz (x ^ 2 + y ^ 2) z + 8 * y * Q5_a (x ^ 2 + y ^ 2) z * Q5_r (x ^ 2 + y ^ 2) z
      + 4 * y * (2 * z + 1) * (Q5_z (x ^ 2 + y ^ 2) z * Q5_r (x ^ 2 + y ^ 2) z + Q5_a (x ^ 2 + y ^ 2) z * Q5_rz (x ^ 2 + y ^ 2) z)) * hcs
  have e_zz : Szz u v z = Szz x y z := by
    unfold Szz; dsimp only; rw [hr]
  -- Congruence determinant identity: det(Rᵀ H R) = (c² + s²)² det(H) = det(H)
  unfold detHess
  rw [← e_xx, ← e_xy, ← e_yy, ← e_xz, ← e_yz, ← e_zz]
  linear_combination
    -(Sxx u v z * (Syy u v z * Szz u v z - Syz u v z ^ 2)
      - Sxy u v z * (Sxy u v z * Szz u v z - Sxz u v z * Syz u v z)
      + Sxz u v z * (Sxy u v z * Syz u v z - Sxz u v z * Syy u v z))
      * (c11 k ^ 2 + s11 k ^ 2 + 1) * hcs

theorem isA1Node_rot (k : Fin 11) {p : ℂ × ℂ × ℂ} (hp : IsA1Node p) : IsA1Node (rot11 k p) := by
  rcases p with ⟨x, y, z⟩
  rcases hp with ⟨hS, hSx, hSy, hSz, hH⟩
  obtain ⟨gx, gy, gz⟩ := grad_rot k x y z
  have hcs := c11_sq_add_s11_sq k
  unfold rot11 IsA1Node
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [S_aff_rot]; exact hS
  · linear_combination c11 k * gx - s11 k * gy + c11 k * hSx - s11 k * hSy
      - Sx (c11 k * x - s11 k * y) (s11 k * x + c11 k * y) z * hcs
  · linear_combination s11 k * gx + c11 k * gy + s11 k * hSx + c11 k * hSy
      - Sy (c11 k * x - s11 k * y) (s11 k * x + c11 k * y) z * hcs
  · rw [gz]; exact hSz
  · rw [detHess_rot]; exact hH

/-- Orbit injectivity on `y = 0` for off-axis points (`x ≠ 0`): since 11 is odd,
    distinct `(k, x, z)` give distinct points in `ℂ³`. -/
theorem rot11_y0_injective {k1 k2 : Fin 11} {x1 z1 x2 z2 : ℂ}
    (hx1 : x1 ≠ 0) (_hx2 : x2 ≠ 0)
    (heq : rot11 k1 (x1, 0, z1) = rot11 k2 (x2, 0, z2)) :
    k1 = k2 ∧ x1 = x2 ∧ z1 = z2 := by
  unfold rot11 at heq
  simp only [mul_zero, sub_zero, add_zero, Prod.mk.injEq] at heq
  rcases heq with ⟨hx, hy, hz⟩
  have hsin_diff : Complex.sin (2 * Real.pi * (k1 : ℕ) / 11 - 2 * Real.pi * (k2 : ℕ) / 11) = 0 := by
    rw [Complex.sin_sub]
    have hmul : x1 * (s11 k1 * c11 k2 - c11 k1 * s11 k2) = 0 := by
      linear_combination hy * c11 k2 - hx * s11 k2
    have h0 : s11 k1 * c11 k2 - c11 k1 * s11 k2 = 0 := (mul_eq_zero.mp hmul).resolve_left hx1
    simpa [c11, s11] using h0
  have hreal_sin : Real.sin (2 * Real.pi * ((k1 : ℤ) - (k2 : ℤ)) / 11) = 0 := by
    have hcast : ((2 * Real.pi * ((k1 : ℤ) - (k2 : ℤ)) / 11 : ℝ) : ℂ)
        = 2 * Real.pi * (k1 : ℕ) / 11 - 2 * Real.pi * (k2 : ℕ) / 11 := by
      push_cast; ring
    have h0 : (Real.sin (2 * Real.pi * ((k1 : ℤ) - (k2 : ℤ)) / 11) : ℂ) = 0 := by
      rw [Complex.ofReal_sin, hcast]; exact hsin_diff
    exact Complex.ofReal_eq_zero.mp h0
  rw [Real.sin_eq_zero_iff] at hreal_sin
  rcases hreal_sin with ⟨m, hm⟩
  have hm_eq : 2 * ((k1 : ℤ) - (k2 : ℤ)) = 11 * m := by
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have h1 : (2 * ((k1 : ℤ) - (k2 : ℤ)) : ℝ) * Real.pi = (11 * m : ℝ) * Real.pi := by
      linarith
    have h2 : (2 * ((k1 : ℤ) - (k2 : ℤ)) : ℝ) = (11 * m : ℝ) := mul_right_cancel₀ hpi h1
    exact_mod_cast h2
  have hk_eq : k1 = k2 := by
    ext
    have h1 := k1.isLt
    have h2 := k2.isLt
    omega
  subst hk_eq
  have hx_eq : x1 = x2 := by
    have hcs := c11_sq_add_s11_sq k1
    linear_combination c11 k1 * hx + s11 k1 * hy - (x1 - x2) * hcs
  exact ⟨rfl, hx_eq, hz⟩

/-- Off-axis rotated points never equal the axial node `(0, 0, -1)`. -/
lemma rot11_y0_ne_axial (k : Fin 11) {x z : ℂ} (hx : x ≠ 0) :
    rot11 k (x, 0, z) ≠ (0, 0, -1) := by
  intro heq
  unfold rot11 at heq
  simp only [mul_zero, sub_zero, add_zero, Prod.mk.injEq] at heq
  rcases heq with ⟨h1, h2, _⟩
  have hcs := c11_sq_add_s11_sq k
  have : x = 0 := by linear_combination c11 k * h1 + s11 k * h2 - x * hcs
  exact hx this

/-- The axial `A_1` node at `(0, 0, -1)`. -/
theorem axial_isA1Node : IsA1Node (0, 0, -1) := by
  unfold IsA1Node S_aff S11 P11 Re11 T11hom Sx Sy Sz detHess
    Sxx Sxy Sxz Syy Syz Szz Re11_x Re11_y Re11_xx Re11_xy Re11_yy
    T11_r T11_z T11_rr T11_rz T11_zz Q5_a Q5_r Q5_z Q5_rr Q5_rz Q5_zz
  unfold Q5
  dsimp only
  norm_num

end Undecic430
