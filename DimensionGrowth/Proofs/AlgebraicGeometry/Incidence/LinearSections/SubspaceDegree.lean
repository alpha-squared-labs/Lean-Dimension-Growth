/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularComponentCover
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! The vanishing ideal of a projective linear space has degree one
in its original embedding. This lets us cut by the given cubic
without using the height of a change of frame. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem subspace_boundedLinearEquations (U : Submodule k (Vec k n)) :
    ∃ forms : List (Poly k n), forms.length ≤ n ∧ (∀ F ∈ forms, F.IsHomogeneous 1) ∧
      zeroLocus k (Ideal.span {F | F ∈ forms}) = (U : Set (Vec k n)) := by
  let V := coordinateAnnihilator U
  let b := finBasis k V
  let A := Matrix.of fun i ↦ (b i : Vec k n)
  let L (i : Fin (finrank k V)) := functionalPolynomial (dotProductEquiv k (Fin n) (A i))
  have ker : LinearMap.ker A.mulVecLin = U := by
    rw [← coordinateAnnihilator_frame, show Submodule.span k (Set.range A.row) = V from subspaceBasis_span b,
      coordinateAnnihilator_involutive]
  refine ⟨List.ofFn L, ?_, ?_, ?_⟩
  · simpa only [List.length_ofFn, finrank_fin_fun] using V.finrank_le
  · intro F hF
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
    exact functionalPolynomial_hom _
  · ext x
    rw [zeroLocus_span]
    simp only [Set.mem_ofPred_eq, List.forall_mem_ofFn_iff, MvPolynomial.aeval_eq_eval]
    rw [← ker]
    change (∀ i, eval x (L i) = 0) ↔ A.mulVec x = 0
    simp only [L, eval_functionalPolynomial]
    exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

theorem subspace_linearEquations (U : Submodule k (Vec k n)) :
    ∃ forms : List (Poly k n), (∀ F ∈ forms, F.IsHomogeneous 1) ∧
      zeroLocus k (Ideal.span {F | F ∈ forms}) = (U : Set (Vec k n)) := by
  obtain ⟨forms,_,linear,locus⟩ := subspace_boundedLinearEquations U
  exact ⟨forms,linear,locus⟩

/-- Arbitrary codimension, including the ambient space and points. -/
theorem subspaceIdeal_degreeOne [IsAlgClosed k] {N d : ℕ} (U : Submodule k (Vec k (N+1)))
    (rank : finrank k U = d+1) : DimDegree (vanishingIdeal k (U : Set (Vec k (N+1)))) d 1 := by
  obtain ⟨forms, linear, locus⟩ := subspace_linearEquations U
  let J := Ideal.span {F | F ∈ forms}
  have covered : projectiveDegreeCover J 1 := by
    simpa only [bot_sup_eq] using (ambientProjective_degreeCover k N).linearSections forms linear
  obtain ⟨l, total, props, cover⟩ := covered
  let piece (i : Fin l.length) := (l.get i).1
  obtain ⟨i, le⟩ := subspace_in_finite_cover U rank piece (by
    intro x hx nz
    obtain ⟨t, ht, mem⟩ := (cover x nz).mp (locus.ge hx)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨j, mem⟩)
  obtain ⟨below, prime, pos, degree⟩ := props _ (l.get_mem i)
  have subset : zeroLocus k (piece i) ⊆ U := (zeroLocus_anti_mono (K := k) below).trans locus.le
  have radical := (vanishingIdeal_zeroLocus_eq_radical (K := k) (piece i)).trans prime.2.1.radical
  have eq := le.antisymm ((vanishingIdeal_anti_mono (k := k) subset).trans_eq radical)
  have dim := subspace_affineDim U
  rw [rank, affineDim, ← eq, coneDimension_of_dimDegree _ prime degree] at dim
  have dims : (l.get i).2.1+1 = d+1 := by exact_mod_cast dim
  have one : (l.get i).2.2 ≤ 1 :=
    (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem (f := fun t ↦ t.2.2) (l.get_mem i))).trans total
  change DimDegree (piece i) (l.get i).2.1 (l.get i).2.2 at degree
  simpa only [eq, Nat.succ.inj dims, one.antisymm pos] using degree

end DimensionGrowth
