/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights

/-! Selecting a prescribed number of short vertex directions in the original integral box. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- The last `t` minima all dominate the first of them; the preceding
minima are at least one in the original relative box. -/
theorem minimumTail_pow_le_product {K : Type} [Field K] [NumberField K] {n a t : ℕ}
    (V : Submodule K (Vec K n)) (rank : finrank K V = a+t) (nonempty : 0 < t) :
    relMinimum V (a+1)^t ≤ ∏ i : Fin (finrank K V), relMinimum V (i.val+1) := by
  have small : 1 ≤ ∏ i : Fin a, relMinimum V (i.val+1) := Finset.one_le_prod₀ fun i _ ↦
    relMinimum_one_le V (by omega) (by omega)
  have positive : 0 ≤ relMinimum V (a+1) := zero_le_one.trans (relMinimum_one_le V (by omega) (by omega))
  rw [rank, Fin.prod_univ_add]
  change _ ≤ (∏ i : Fin a, relMinimum V (i.val+1)) * ∏ j : Fin t, relMinimum V (a+j.val+1)
  have tail : relMinimum V (a+1)^t ≤ ∏ j : Fin t, relMinimum V (a+j.val+1) := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ positive) (fun j _ ↦ relMinimum_mono V (by omega) (by omega))
  exact tail.trans (le_mul_of_one_le_left ((pow_nonneg positive _).trans tail) small)

/-- The square of the penultimate minimum is bounded by the product of all minima. -/
theorem penultimateMinimum_sq {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (V : Submodule K (Vec K n)) (rank : finrank K V = a+2) :
    relMinimum V (a+1)^2 ≤ ∏ i : Fin (finrank K V), relMinimum V (i.val+1) :=
  minimumTail_pow_le_product V rank (by decide)

/-- The first r vectors of a short frame span a subspace whose last minimum is at most 2T. -/
theorem shortVertexSubspace_of_minimum {K : Type} [Field K] [NumberField K] {n r : ℕ}
    (V : Submodule K (Vec K n)) (rank : r ≤ finrank K V) {T : ℝ} (pos : 0 ≤ T)
    (cap : relMinimum V r ≤ T) :
    ∃ U ≤ V, finrank K U = r ∧ relMinimum U r ≤ 2*T := by
  classical
  obtain ⟨b, box⟩ := relativeMinimumBasis V
  let j (i : Fin r) : Fin (finrank K V) := ⟨i.val, by omega⟩
  let v (i : Fin r) := (b (j i) : Vec K n)
  have independent : LinearIndependent K v := (b.linearIndependent.map' V.subtype (by simp)).comp j
    (fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin (finrank K V) ↦ i.val) h))
  let U := Submodule.span K (Set.range v)
  have dim : finrank K U = r := (finrank_span_eq_card independent).trans (Fintype.card_fin _)
  refine ⟨U, Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (b (j i)).property), dim, ?_⟩
  have inside : U ≤ integralBoxSpan U (2*T) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have short : relMinimum V (i.val+1) ≤ T := (relMinimum_mono V i.isLt rank).trans cap
    have h := box (j i)
    exact Submodule.subset_span ⟨Submodule.subset_span ⟨i,rfl⟩, h.1,
      fun k v ↦ (h.2 k v).trans (mul_le_mul_of_nonneg_left short (by norm_num))⟩
  exact relMinimum_le_of_rank U (by positivity) (dim.ge.trans (Submodule.finrank_mono inside))

theorem shortVertexHyperplane_of_minimum {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (V : Submodule K (Vec K n)) (rank : finrank K V = a+2) {T : ℝ} (pos : 0 ≤ T)
    (cap : relMinimum V (a+1) ≤ T) :
    ∃ U ≤ V, finrank K U = a+1 ∧ relMinimum U (a+1) ≤ 2*T :=
  shortVertexSubspace_of_minimum V (by omega) pos cap

/-- A subspace of rank a+2 with product of relative minima at most T²
contains a rank-(a+1) subspace whose last relative minimum is at most 2T. -/
theorem shortVertexHyperplane {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (V : Submodule K (Vec K n)) (rank : finrank K V = a+2) {T : ℝ} (pos : 0 ≤ T)
    (bound : (∏ i : Fin (finrank K V), relMinimum V (i.val+1)) ≤ T^2) :
    ∃ U ≤ V, finrank K U = a+1 ∧ relMinimum U (a+1) ≤ 2*T := by
  have cap := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) pos ((penultimateMinimum_sq V rank).trans bound)
  exact shortVertexHyperplane_of_minimum V rank pos cap

end DimensionGrowth
