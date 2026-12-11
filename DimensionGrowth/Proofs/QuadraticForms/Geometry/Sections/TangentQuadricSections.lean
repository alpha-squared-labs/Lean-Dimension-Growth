/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFlags
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! At a smooth point where the second fundamental form is nonzero,
the section must be a hyperplane in a five-dimensional vector space
on which the quadratic polar vanishes. We count the actual Grassmann
chart points corresponding to those hyperplanes. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped BigOperators Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {r s n : ℕ}

theorem chartSectionMap_injective (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) :
    Function.Injective (chartSectionMap e W) := by
  intro h h' eq
  funext i
  simpa only [chartSectionMap, LinearMap.coe_mk, AddHom.coe_mk, chartVector, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl] using congrFun eq (e (.inl i))

/-- The normalized pivot block makes the graph determine its matrix
entries uniquely. -/
theorem chartSection_injective (e : Fin r ⊕ Fin s ≃ Fin n) :
    Function.Injective (chartSection (k := k) e) := by
  intro W V eq
  funext a
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  let h : Vec k r := Pi.single i 1
  have inV : chartSectionMap e W h ∈ chartSection e V := eq ▸ chartVector_mem e W h
  simpa [chartSectionMap, chartVector, h, Pi.single_apply, Matrix.vecMul, dotProduct, entryMatrix,
    ite_mul] using (inV j).symm

theorem chartInHyperplane_iff (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) (g : Vec k n) :
    chartInHyperplane e W g ↔ ∀ y ∈ chartSection e W, dot y g = 0 := by
  let P := g ∘ e ∘ Sum.inl
  let N := g ∘ e ∘ Sum.inr
  have expand (h : Vec k r) :
      dot (chartSectionMap e W h) g = ∑ i, h i * (P i + ∑ j, W (finProdFinEquiv (i,j)) * N j) := by
    rw [dot, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [chartSectionMap, LinearMap.coe_mk, AddHom.coe_mk, chartVector, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, P, N, Matrix.vecMul, dotProduct, entryMatrix,
      Matrix.of_apply, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin s)) (t := Finset.univ (α := Fin r))]
  rw [← chartSectionMap_range]
  constructor
  · rintro hyp _ ⟨h, rfl⟩
    rw [expand]
    exact Finset.sum_eq_zero fun i _ ↦ by
      change h i * (g (e (.inl i)) + _) = 0
      rw [show (∑ j, W (finProdFinEquiv (i,j)) * N j) = -g (e (.inl i)) from hyp i]; simp
  · intro van i
    have eq := van _ ⟨Pi.single i 1, rfl⟩
    rw [expand] at eq
    apply eq_neg_of_add_eq_zero_right
    simpa [Pi.single_apply, ite_mul, P, N] using eq

/-- On a five-dimensional hyperplane where Q has a nonzero value, at
most two four-dimensional chart sections can annihilate Q identically.
The second conclusion counts distinct original matrices. -/
theorem tangentQuadricSections_card [IsAlgClosed k] (e : Fin 4 ⊕ Fin 2 ≃ Fin 6) (g : Vec k 6)
    (hg : g ≠ 0) {Q : Poly k 6} (hom : Q.IsHomogeneous 2)
    (witness : ∃ v, dot v g = 0 ∧ eval v Q ≠ 0) :
    let S := {W | chartInHyperplane e W g ∧ ∀ y ∈ chartSection e W, eval y Q = 0}
    S.Finite ∧ S.ncard ≤ 2 := by
  classical
  intro S
  let l := dotProductEquiv k (Fin 6) g
  let T := LinearMap.ker l
  have inT (v : Vec k 6) : v ∈ T ↔ dot v g = 0 := by
    change g ⬝ᵥ v = 0 ↔ v ⬝ᵥ g = 0
    rw [dotProduct_comm g v]
  have rank : finrank k T = 5 := by
    have le := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr hg)
    rw [finrank_fin_fun] at le
    change finrank k T + 1 = 6 at le
    omega
  let E := ((finBasis k T).reindex (finCongr rank)).equivFun.symm
  let J := T.subtype.comp E.toLinearMap
  let P := linearPullback J Q
  have np : P ≠ 0 := by
    obtain ⟨v, hv, nz⟩ := witness
    let b := E.symm ⟨v, (inT v).mpr hv⟩
    have jb : J b = v := congrArg Subtype.val (E.apply_symm_apply _)
    intro zero
    apply nz
    rw [← jb, ← eval_linearPullback, show linearPullback J Q = 0 from zero, map_zero]
  obtain ⟨A, B, alt⟩ := quadricHyperplane_alternatives (n := 4) np (homogeneous_linearPullback J hom).totalDegree_le
  let pair : Finset (Set (Vec k 6)) := {J '' A, J '' B}
  have maps : Set.MapsTo (chartSection e) S (pair : Set _) := by
    intro W hw
    let f := chartSectionMap e W
    have lift (h) : f h ∈ T := (inT _).mpr ((chartInHyperplane_iff ..).mp hw.1 _
      (chartVector_mem e W h))
    let f' := E.symm.toLinearMap.comp (f.codRestrict T lift)
    have recover (h) : J (f' h) = f h := congrArg Subtype.val (E.apply_symm_apply _)
    have inj : Function.Injective f' := fun a b eq ↦ chartSectionMap_injective e W
      ((recover a).symm.trans ((congrArg J eq).trans (recover b)))
    let U := LinearMap.range f'
    have ud : finrank k U = 4 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
    have van (x) (hx : x ∈ U) : eval x P = 0 := by
      obtain ⟨h, rfl⟩ := hx
      rw [show P = linearPullback J Q from rfl, eval_linearPullback, recover]
      exact hw.2 _ (chartVector_mem e W h)
    have imageU : J '' (U : Set _) = chartSection e W := by
      rw [← chartSectionMap_range]
      ext y
      constructor
      · rintro ⟨v, hv, eq⟩
        obtain ⟨h, rfl⟩ := hv
        exact ⟨h, (recover h).symm.trans eq⟩
      · rintro ⟨h, eq⟩
        exact ⟨f' h, ⟨h, rfl⟩, (recover h).trans eq⟩
    rw [← imageU]
    rcases alt U ud van with eq | eq <;> simp [eq, pair]
  have inj := (chartSection_injective (k := k) e).injOn (s := S)
  refine ⟨Set.Finite.of_injOn maps inj pair.finite_toSet, ?_⟩
  calc S.ncard ≤ (pair : Set _).ncard :=
      Set.ncard_le_ncard_of_injOn (chartSection e) (fun _ h ↦ maps h) inj pair.finite_toSet
    _ ≤ 2 := by rw [Set.ncard_coe_finset]; exact Finset.card_le_two

end DimensionGrowth
