/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularComponentCover
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.Nullstellensatz

/-! The singular lines in a fixed section of a cubic fourfold. A
projective surface component contributes at most its degree as soon as
the section excludes a point of it. This bound also covers components
of dimensions zero and one in the same singular locus. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem finite_ncard_of_cover {α ι : Type*} [Fintype ι] (S : Set α) (T : ι → Set α)
    (b : ι → ℕ) (cover : ∀ x ∈ S, ∃ i, x ∈ T i)
    (bound : ∀ i, (T i).Finite ∧ (T i).ncard ≤ b i) :
    S.Finite ∧ S.ncard ≤ ∑ i, b i := by
  classical
  have sub : S ⊆ ⋃ i, T i := fun x hx ↦ Set.mem_iUnion.mpr (cover x hx)
  have fin := Set.finite_iUnion (fun i ↦ (bound i).1)
  exact ⟨fin.subset sub, ((Set.ncard_le_ncard sub fin).trans
    (Set.ncard_iUnion_le_of_fintype T)).trans (Finset.sum_le_sum fun i _ ↦ (bound i).2)⟩

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}

/-- Lines cut by a section on an integral point, curve or surface,
counted in the original embedding. -/
theorem componentSection_lines_count (P : Ideal (Poly k n)) (hp : IsProjectiveIdeal P)
    {d δ : ℕ} (degree : DimDegree P d δ) (dim : d ≤ 2) (U : Submodule k (Vec k n))
    (proper : d = 2 → ¬ zeroLocus k P ⊆ (U : Set _)) :
    let S := {W : Submodule k (Vec k n) | finrank k W = 2 ∧ W ≤ U ∧
      P ≤ vanishingIdeal k (W : Set (Vec k n))}
    S.Finite ∧ S.ncard ≤ δ := by
  classical
  let S := {W : Submodule k (Vec k n) | finrank k W = 2 ∧ W ≤ U ∧ P ≤ vanishingIdeal k (W : Set (Vec k n))}
  have compare (J : Ideal (Poly k n)) (degreeJ : DimDegree J 1 δ)
      (le : ∀ W ∈ S, J ≤ vanishingIdeal k (W : Set (Vec k n))) : S.Finite ∧ S.ncard ≤ δ := by
    obtain ⟨fin, count⟩ := linearComponents_count J degreeJ
    have sub : S ⊆ {W : Submodule k (Vec k n) | finrank k W = 2 ∧ J ≤ vanishingIdeal k (W : Set (Vec k n))} :=
      fun W h ↦ ⟨h.1, le W h⟩
    exact ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans count⟩
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
  · have empty : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro W ⟨rank, _, le⟩
      have sub : (W : Set _) ⊆ zeroLocus k P := fun x hx f hf ↦ le hf x hx
      have h := affineDim_mono sub
      rw [subspace_affineDim, rank, affineDim, vanishingIdeal_zeroLocus_eq_radical,
        hp.2.1.radical, coneDimension_of_dimDegree _ hp degree] at h
      norm_num at h
    change S.Finite ∧ S.ncard ≤ δ
    simp [empty]
  · exact compare P degree fun _ h ↦ h.2.2
  · obtain ⟨x, hx, out⟩ := Set.not_subset.mp (proper rfl)
    obtain ⟨f, nz, ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem out inferInstance
    let L := functionalPolynomial f
    have avoid : L ∉ P := fun h ↦ nz ((eval_functionalPolynomial f x).symm.trans (hx L h))
    have sec := section_dimDegree (d := 1) P hp degree (functionalPolynomial_hom f) avoid (by decide)
    refine compare (P ⊔ Ideal.span {L}) (by simpa only [one_mul] using sec) ?_
    intro W h
    refine sup_le h.2.2 ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    intro y hy
    change eval y L = 0
    rw [show L = functionalPolynomial f from rfl, eval_functionalPolynomial]
    exact (Submodule.map_le_iff_le_comap.mp ker.le) (h.2.1 hy)

/-- If no two-dimensional piece of the singular cover is contained in
the section, all its singular lines together cost at most the total
degree of that cover. -/
theorem singularSection_lines_count {F : Poly k 6} (U : Submodule k (Vec k 6))
    (l : List (Ideal (Poly k 6) × ℕ × ℕ))
    (good : ∀ t ∈ l, IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2 ∧ t.2.1 ≤ 2)
    (cover : ∀ x ∈ singularCone F, x ≠ 0 → ∃ t ∈ l, x ∈ zeroLocus k t.1)
    (proper : ∀ t ∈ l, t.2.1 = 2 → ¬ zeroLocus k t.1 ⊆ (U : Set _)) :
    let S := {W : Submodule k (Vec k 6) | finrank k W = 2 ∧ W ≤ U ∧ (W : Set _) ⊆ singularCone F}
    S.Finite ∧ S.ncard ≤ (l.map (fun t ↦ t.2.2)).sum := by
  let part (i : Fin l.length) := {W : Submodule k (Vec k 6) | finrank k W = 2 ∧ W ≤ U ∧
    (l.get i).1 ≤ vanishingIdeal k (W : Set (Vec k 6))}
  have each (i : Fin l.length) := componentSection_lines_count (l.get i).1
    (good _ (l.get_mem i)).1 (good _ (l.get_mem i)).2.2.1 (good _ (l.get_mem i)).2.2.2 U
    (proper _ (l.get_mem i))
  have sum : ∑ i : Fin l.length, (l.get i).2.2 = (l.map (fun t ↦ t.2.2)).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (l.ofFn_getElem_eq_map (fun t ↦ t.2.2))
  rw [← sum]
  apply finite_ncard_of_cover _ part _ _ each
  rintro W ⟨rank, sub, singular⟩
  obtain ⟨i, hi⟩ := subspace_in_finite_cover W (d := 1) rank (fun i : Fin l.length ↦ (l.get i).1) (by
    intro x hx nx
    obtain ⟨t, ht, mem⟩ := cover x (singular hx) nx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨i, mem⟩)
  exact ⟨i, rank, sub, hi⟩

end DimensionGrowth
