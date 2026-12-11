/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A common zero locus of arbitrarily many equations of bounded degree
has uniformly bounded complexity. This applies to the full Galois orbit
of the equations defining a chart. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem boundedPolynomialLocus_complexity (n d : ℕ) :
    ∃ b, ∀ (K : Type) [Field K] (P : Set (Poly K n)), (∀ p ∈ P, p.totalDegree ≤ d) →
      complexity {x | ∀ p ∈ P, eval x p = 0} b := by
  classical
  let N := Nat.card {s : Fin n →₀ ℕ // ∀ j, s j ≤ d}
  refine ⟨n + (N+d) + 1,?_⟩
  intro K _ P deg
  let V := Submodule.span K P
  have small : V ≤ restrictTotalDegree (Fin n) K d :=
    Submodule.span_le.mpr fun p hp ↦ (mem_restrictTotalDegree _ _ _).mpr (deg p hp)
  have box := small.trans (restrictTotalDegree_le_restrictDegree (Fin n) K d)
  let : Module.Finite K V := Module.Finite.of_injective (Submodule.inclusion small)
    (Submodule.inclusion_injective small)
  let B := finBasis K V
  have cap : finrank K V ≤ N := (Submodule.finrank_mono box).trans_eq
    (finrank_eq_nat_card_basis (basisRestrictSupport K {s : Fin n →₀ ℕ | ∀ j, s j ≤ d}))
  let Q : Chart K n := ⟨List.ofFn (fun i ↦ (B i : Poly K n)),[]⟩
  have bounded : Q.bounded (N+d) := by
    refine ⟨by simpa [Q] using cap.trans (Nat.le_add_right N d),?_⟩
    intro p hp
    obtain ⟨i,rfl⟩ : ∃ i, (B i : Poly K n) = p := by simpa [Q] using hp
    exact ((mem_restrictTotalDegree _ _ _).mp (small (B i).property)).trans (Nat.le_add_left d N)
  convert Chart.complexity_carrier bounded using 1
  ext x
  let e := (aeval x : Poly K n →ₐ[K] K).toLinearMap
  have ker (p : Poly K n) : p ∈ e.ker ↔ eval x p = 0 := by
    change aeval x p = 0 ↔ _
    rw [aeval_eq_eval]
  change (∀ p ∈ P, eval x p = 0) ↔ _
  simp only [Q,Chart.carrier,Set.mem_ofPred_eq,List.mem_ofFn,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,forall_exists_index,forall_apply_eq_imp_iff]
  constructor
  · intro van i
    exact (ker _).mp ((Submodule.span_le.mpr (fun p hp ↦ (ker p).mpr (van p hp)) : V ≤ e.ker) (B i).property)
  · intro van p hp
    apply (ker _).mp
    have all : V ≤ e.ker := by
      intro q hq
      have le : V.subtype '' Set.range B ⊆ e.ker := by
        rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
        exact (ker _).mpr (van i)
      have elements := Submodule.span_le.mpr le
      rw [← Submodule.map_span,B.span_eq,Submodule.map_top,V.range_subtype] at elements
      exact elements hq
    exact all (Submodule.subset_span hp)

end DimensionGrowth
