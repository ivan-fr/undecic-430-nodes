import Undecic430.FamilyC

/-!
# Main Theorem: A Degree-11 Nodal Surface in `ℙ³(ℂ)` with 430 Ordinary Double Points

This module assembles:
- 1 axial `A_1` node at `(0, 0, -1)`
- 25 × 11 = 275 `A_1` nodes from the `C_11`-orbits of Family A (`R5(u) = Q_u(x) = 0`, `z = u*x`)
- 4 × 11 = 44 `A_1` nodes from the `C_11`-orbits of Family B (`P_L0(x) = 0`, `z = -x - 1`)
- 10 × 11 = 110 `A_1` nodes from the `C_11`-orbits of Family C (`P_ext(x) = 0`, `z = Z_ext(x)`)

Total: `1 + (25 + 4 + 10) × 11 = 430` pairwise distinct ordinary double points (`A_1` nodes)
on the homogeneous degree-11 integer surface `S11(x, y, z, w) = 0`, improving Chmutov's 1992
lower bound `μ(11) ≥ 425` to `μ(11) ≥ 430`.
-/

namespace Undecic430

open Complex Polynomial

/-- The 25 off-axis nodes of Family A on the reflection plane `y = 0`. -/
noncomputable def familyAPts : Finset (ℂ × ℂ) :=
  R5Poly.roots.toFinset.biUnion fun u =>
    (QuPoly u).roots.toFinset.image fun x => (x, u * x)

/-- The 4 off-axis nodes of Family B on the reflection plane `y = 0`. -/
noncomputable def familyBPts : Finset (ℂ × ℂ) :=
  PL0Poly.roots.toFinset.image fun x => (x, -x - 1)

/-- The 10 off-axis nodes of Family C on the reflection plane `y = 0`. -/
noncomputable def familyCPts : Finset (ℂ × ℂ) :=
  PextPoly.roots.toFinset.image fun x => (x, Zext_eval x)

lemma familyAPts_card : familyAPts.card = 25 := by
  unfold familyAPts
  rw [Finset.card_biUnion]
  · calc ∑ u ∈ R5Poly.roots.toFinset, ((QuPoly u).roots.toFinset.image fun x => (x, u * x)).card
        = ∑ u ∈ R5Poly.roots.toFinset, (QuPoly u).roots.toFinset.card := by
            refine Finset.sum_congr rfl fun u _ => ?_
            exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
      _ = ∑ _u ∈ R5Poly.roots.toFinset, 5 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu0 : R5_eval u = 0 := by
              rw [← R5Poly_eval]
              exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hu)
            exact QuPoly_roots_card hu0
      _ = R5Poly.roots.toFinset.card * 5 := by simp
      _ = 25 := by rw [R5Poly_roots_card]
  · intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨x1, hx1, rfl⟩
    rcases hp2 with ⟨x2, hx2, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hz⟩
    have hu1_0 : R5_eval u1 = 0 := by
      rw [← R5Poly_eval]; exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hu1))
    have hx1_0 : (QuPoly u1).eval x2 = 0 :=
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx1)
    have hx1_ne : x2 ≠ 0 := (familyA_isA1Node hu1_0 hx1_0).1
    exact hne (mul_right_cancel₀ hx1_ne hz.symm)

lemma familyBPts_card : familyBPts.card = 4 := by
  unfold familyBPts
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), PL0Poly_roots_card]

lemma familyCPts_card : familyCPts.card = 10 := by
  unfold familyCPts
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), PextPoly_roots_card]

lemma familyA_disjoint_B : Disjoint familyAPts familyBPts := by
  rw [Finset.disjoint_left]
  intro p hpA hpB
  unfold familyAPts at hpA; unfold familyBPts at hpB
  rw [Finset.mem_biUnion] at hpA
  rcases hpA with ⟨u, hu, hpAu⟩
  rw [Finset.mem_image] at hpAu hpB
  rcases hpAu with ⟨xA, _, rfl⟩
  rcases hpB with ⟨xB, hxB, heq⟩
  have hu0 : R5_eval u = 0 := by
    rw [← R5Poly_eval]; exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hu)
  have hxB0 : PL0_eval xB = 0 := by
    rw [← PL0Poly_eval]; exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hxB)
  exact familyA_disjoint_familyB hu0 hxB0 heq.symm

lemma familyC_disjoint_A : Disjoint familyCPts familyAPts := by
  rw [Finset.disjoint_left]
  intro p hpC hpA
  unfold familyCPts at hpC; unfold familyAPts at hpA
  rw [Finset.mem_image] at hpC
  rw [Finset.mem_biUnion] at hpA
  rcases hpC with ⟨xC, hxC, rfl⟩
  rcases hpA with ⟨u, hu, hpAu⟩
  rw [Finset.mem_image] at hpAu
  rcases hpAu with ⟨xA, _, heq⟩
  have hu0 : R5_eval u = 0 := by
    rw [← R5Poly_eval]; exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hu)
  have hxC0 : Pext_eval xC = 0 := by
    rw [← PextPoly_eval]; exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hxC)
  exact familyC_disjoint_familyA hu0 hxC0 heq.symm

lemma familyC_disjoint_B : Disjoint familyCPts familyBPts := by
  rw [Finset.disjoint_left]
  intro p hpC hpB
  unfold familyCPts at hpC; unfold familyBPts at hpB
  rw [Finset.mem_image] at hpC hpB
  rcases hpC with ⟨xC, hxC, rfl⟩
  rcases hpB with ⟨xB, _, heq⟩
  have hxC0 : Pext_eval xC = 0 := by
    rw [← PextPoly_eval]; exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hxC)
  exact familyC_disjoint_familyB hxC0 heq.symm

/-- All 39 off-axis `A_1` node orbits on the reflection plane `y = 0`. -/
noncomputable def all39Orbits : Finset (ℂ × ℂ) :=
  familyAPts ∪ familyBPts ∪ familyCPts

lemma all39Orbits_card : all39Orbits.card = 39 := by
  unfold all39Orbits
  have hdisjAB : Disjoint familyAPts familyBPts := familyA_disjoint_B
  have hdisjC : Disjoint (familyAPts ∪ familyBPts) familyCPts :=
    Finset.disjoint_union_left.mpr ⟨familyC_disjoint_A.symm, familyC_disjoint_B.symm⟩
  rw [Finset.card_union_of_disjoint hdisjC, Finset.card_union_of_disjoint hdisjAB,
    familyAPts_card, familyBPts_card, familyCPts_card]

lemma all39Orbits_spec {p : ℂ × ℂ} (hp : p ∈ all39Orbits) :
    p.1 ≠ 0 ∧ IsA1Node (p.1, 0, p.2) := by
  unfold all39Orbits at hp
  simp only [Finset.mem_union] at hp
  rcases hp with (hpA | hpB) | hpC
  · unfold familyAPts at hpA
    rw [Finset.mem_biUnion] at hpA
    rcases hpA with ⟨u, hu, hpAu⟩
    rw [Finset.mem_image] at hpAu
    rcases hpAu with ⟨x, hx, rfl⟩
    have hu0 : R5_eval u = 0 := by
      rw [← R5Poly_eval]; exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hu)
    have hx0 : (QuPoly u).eval x = 0 :=
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    exact familyA_isA1Node hu0 hx0
  · unfold familyBPts at hpB
    rw [Finset.mem_image] at hpB
    rcases hpB with ⟨x, hx, rfl⟩
    have hx0 : PL0_eval x = 0 := by
      rw [← PL0Poly_eval]; exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    exact familyB_isA1Node hx0
  · unfold familyCPts at hpC
    rw [Finset.mem_image] at hpC
    rcases hpC with ⟨x, hx, rfl⟩
    have hx0 : Pext_eval x = 0 := by
      rw [← PextPoly_eval]; exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    exact familyC_isA1Node hx0

/-- All 429 off-axis `A_1` nodes in `ℂ³` generated by rotating the 39 orbits by `C_11`. -/
noncomputable def offAxis429Nodes : Finset (ℂ × ℂ × ℂ) :=
  (Finset.univ (α := Fin 11) ×ˢ all39Orbits).image fun kp =>
    rot11 kp.1 (kp.2.1, 0, kp.2.2)

lemma offAxis429Nodes_card : offAxis429Nodes.card = 429 := by
  unfold offAxis429Nodes
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, all39Orbits_card]
  · intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and] at ha hb
    have ha0 := (all39Orbits_spec ha).1
    have hb0 := (all39Orbits_spec hb).1
    obtain ⟨hk, hx, hz⟩ := rot11_y0_injective ha0 hb0 heq
    exact Prod.ext hk (Prod.ext hx hz)

/-- The complete set of 430 ordinary double points (`A_1` nodes) on `S11`. -/
noncomputable def all430Nodes : Finset (ℂ × ℂ × ℂ) :=
  insert (0, 0, -1) offAxis429Nodes

/-- **Main Theorem:** The explicit homogeneous degree-11 integer surface
    `S11(x, y, z, w) = P11(x, y, z) + (2z + w) * Q5(x^2 + y^2, z, w)^2 = 0`
    possesses at least **430** pairwise distinct ordinary double points (`A_1` nodes)
    in the affine chart `ℂ³ ⊂ ℙ³(ℂ)`, improving the 1992 Chmutov lower bound `μ(11) ≥ 425`. -/
theorem exists_430_A1_nodes_undecic :
    ∃ pts : Finset (ℂ × ℂ × ℂ), pts.card = 430 ∧ ∀ p ∈ pts, IsA1Node p := by
  refine ⟨all430Nodes, ?_, ?_⟩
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
    rcases hp with rfl | hpOff
    · exact axial_isA1Node
    · unfold offAxis429Nodes at hpOff
      rw [Finset.mem_image] at hpOff
      rcases hpOff with ⟨⟨k, ⟨x, z⟩⟩, hmem, rfl⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and] at hmem
      exact isA1Node_rot k (all39Orbits_spec hmem).2

end Undecic430
