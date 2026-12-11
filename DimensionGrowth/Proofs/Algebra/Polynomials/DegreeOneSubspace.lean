/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! An integral projective variety of embedded degree one is linear.
Cut through all but one of a set of independent points. The degree budget
leaves just one component in the cut as soon as another point remains. -/

public noncomputable section
open Module MvPolynomial Submodule
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem singleton_of_degree_budget (l : List (Ideal (Poly k n) × ℕ × ℕ))
    (budget : (l.map (fun t ↦ t.2.2)).sum ≤ 1) (pos : ∀ t ∈ l, 0 < t.2.2) (nonempty : l ≠ []) :
    ∃ t, l = [t] ∧ t.2.2 = 1 := by
  cases l with
  | nil => exact False.elim (nonempty rfl)
  | cons t s =>
    have pt := pos t List.mem_cons_self
    cases s with
    | nil => exact ⟨t, rfl, by simp at budget; omega⟩
    | cons u us =>
      have pu := pos u (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons] at budget
      omega

/-- Over any field, a projective prime of dimension d and degree one
contains at most d+1 linearly independent vectors in its affine cone. -/
theorem degreeOne_independent_points (d : ℕ) (P : Ideal (Poly k n)) (prime : IsProjectiveIdeal P)
    (degree : DimDegree P d 1) (T : Finset (Vec k n)) (inside : ∀ x ∈ T, x ∈ zeroLocus k P)
    (indep : LinearIndepOn k id (T : Set (Vec k n))) : T.card ≤ d+1 := by
  classical
  induction d using Nat.strong_induction_on generalizing P T with
  | ind d ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    let A := T.erase x
    have card : A.card+1 = T.card := Finset.card_erase_add_one hx
    rcases A.eq_empty_or_nonempty with empty | ⟨y, hy⟩
    · rw [empty] at card; simp at card; omega
    have sub : A ⊆ T := Finset.erase_subset _ _
    have outside : x ∉ span k (A : Set (Vec k n)) := by
      simpa [A, Finset.coe_erase] using (linearIndepOn_iff_notMem_span.mp indep x hx)
    obtain ⟨f, fx, ker⟩ := (span k (A : Set (Vec k n))).exists_dual_map_eq_bot_of_notMem outside inferInstance
    let L := functionalPolynomial f
    have cut (z) (hz : z ∈ A) : eval z L = 0 := by
      rw [show L = functionalPolynomial f from rfl, eval_functionalPolynomial]
      exact (Submodule.mem_bot k).mp (ker ▸ (show f z ∈ (span k (A : Set (Vec k n))).map f from
        ⟨z, subset_span hz, rfl⟩))
    have proper : L ∉ P := fun h ↦ fx ((eval_functionalPolynomial f x).symm.trans (inside x hx _ h))
    obtain ⟨l, total, props, cover⟩ := properSection_components P prime degree (functionalPolynomial_hom f) proper
      (by decide)
    have covered (z) (hz : z ∈ A) : ∃ t ∈ l, z ∈ zeroLocus k t.1 :=
      (cover z (indep.ne_zero (sub hz))).mp ((mem_zeroLocus_principalSection P L z).mpr
        ⟨inside z (sub hz), cut z hz⟩)
    obtain ⟨t, single, one⟩ := singleton_of_degree_budget l (by simpa using total)
      (fun t ht ↦ (props t ht).2.2.2.1) (by
        obtain ⟨t, ht, _⟩ := covered y hy
        rintro rfl
        exact List.not_mem_nil ht)
    have ht : t ∈ l := single ▸ List.mem_singleton_self t
    obtain ⟨_, projective, dim, _, deg⟩ := props t ht
    have bound := ih t.2.1 (by omega) t.1 projective (one ▸ deg) A (fun z hz ↦ by
      obtain ⟨u, hu, mem⟩ := covered z hz
      rw [single, List.mem_singleton] at hu
      exact hu ▸ mem) (indep.mono sub)
    omega

/-- Over an algebraically closed field the geometric cone of a
degree-one projective prime is a linear subspace with vector rank d+1. -/
theorem degreeOne_projective_subspace [IsAlgClosed k] (P : Ideal (Poly k n)) (prime : IsProjectiveIdeal P)
    {d : ℕ} (degree : DimDegree P d 1) :
    ∃ U : Submodule k (Vec k n), finrank k U = d+1 ∧ zeroLocus k P = (U : Set _) := by
  classical
  let U := span k (zeroLocus k P)
  let J := vanishingIdeal k (U : Set (Vec k n))
  have sub : zeroLocus k P ⊆ (U : Set _) := fun _ hx ↦ subset_span hx
  have radical := (vanishingIdeal_zeroLocus_eq_radical (K := k) P).trans prime.2.1.radical
  have dim := coneDimension_of_dimDegree P prime degree
  have lower := affineDim_mono sub
  rw [subspace_affineDim, affineDim, radical, dim] at lower
  obtain ⟨T, inside, card, _, indep⟩ := exists_finset_span_eq_linearIndepOn k (zeroLocus k P)
  have upper := degreeOne_independent_points d P prime degree T (fun _ h ↦ inside h) indep
  have rank : finrank k U = d+1 := (card ▸ upper).antisymm (by exact_mod_cast lower)
  refine ⟨U, rank, ?_⟩
  have le : J ≤ P := radical ▸ vanishingIdeal_anti_mono sub
  have eq : J = P := by
    by_contra ne
    obtain ⟨g, hp, hj⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le ne)
    have pr := (subspaceIdeal_dimension U rank).1
    let : J.IsPrime := pr.2.1
    have nonzero : Ideal.Quotient.mk J g ≠ 0 := fun hz ↦ hj (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective le)
      (mem_nonZeroDivisors_of_ne_zero nonzero)
      (show Ideal.Quotient.factor le (Ideal.Quotient.mk J g) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp)
    rw [dim, show ringKrullDim (Poly k n ⧸ J) = finrank k U from subspace_affineDim U, rank] at drop
    have : d+1+1 ≤ d+1 := by exact_mod_cast drop
    omega
  rw [← eq]
  exact subspace_zeroLocus U

end DimensionGrowth
