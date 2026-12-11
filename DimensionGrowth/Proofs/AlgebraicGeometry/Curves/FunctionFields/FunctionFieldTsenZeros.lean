/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The dimension input for Tsen's theorem. Over an algebraically
closed field a system of fewer equations than variables passing through
the origin has a second common zero. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.FunctionFieldTsen
variable {k : Type*} [Field k] {σ : Type*} [Fintype σ]

omit [Fintype σ] in
private theorem coordinateHeight (a : Finset σ) :
    (a.card : ℕ∞) ≤ (Ideal.span (X '' (a : Set σ) : Set (MvPolynomial σ k))).height := by
  classical
  let I (t : Finset σ) := Ideal.span (X '' (t : Set σ) : Set (MvPolynomial σ k))
  have prime (t : Finset σ) : (I t).IsPrime := span_X_image_isPrime _
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have le : I t ≤ I (insert i t) := Ideal.span_mono (Set.image_mono (by simp))
    have mem : X i ∈ I (insert i t) := Ideal.subset_span ⟨i,Finset.mem_insert_self i t,rfl⟩
    have nmem : X i ∉ I t := by
      change X i ∉ Ideal.span (X '' (t : Set σ) : Set (MvPolynomial σ k))
      rw [span_X_image_eq_ker_aeval_ite_mem]
      simp [RingHom.mem_ker,hi]
    have strict : I t < I (insert i t) := lt_of_le_of_ne le (fun h ↦ nmem (h ▸ mem))
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (add_le_add ih (le_refl (1 : ℕ∞))).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)

/-- A common zero at the origin of fewer equations than coordinates
over an algebraically closed field cannot be isolated as the entire
affine zero set. The polynomials can have arbitrary positive degrees. -/
theorem exists_nonzero_common_zero [IsAlgClosed k] {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial σ k) (origin : ∀ i, eval (0 : σ → k) (F i) = 0)
    (width : Fintype.card ι < Fintype.card σ) :
    ∃ x : σ → k, x ≠ 0 ∧ ∀ i, eval x (F i) = 0 := by
  classical
  let I := Ideal.span (Set.range F)
  let P := vanishingIdeal k ({0} : Set (σ → k))
  by_contra! only
  have locus : zeroLocus k I = {0} := by
    ext x
    rw [zeroLocus_span,Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      obtain ⟨i,hi⟩ := only x hx
      exact hi (h _ ⟨i,rfl⟩)
    · rintro rfl p ⟨i,rfl⟩
      exact origin i
  have rad : I.radical = P := (vanishingIdeal_zeroLocus_eq_radical (K := k) I).symm.trans
    (congrArg (vanishingIdeal k) locus)
  have minP : P ∈ I.minimalPrimes := by
    rw [← I.radical_minimalPrimes,rad,Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have high : (Fintype.card σ : ℕ∞) ≤ P.height := by
    refine (coordinateHeight (k := k) (Finset.univ : Finset σ)).trans ?_
    apply Ideal.height_mono
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp)
  have low := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range F) minP
  have card : (Set.range F).ncard ≤ Fintype.card ι := by
    exact (Finite.card_range_le F).trans_eq Nat.card_eq_fintype_card
  exact (Nat.not_le_of_lt width) (by exact_mod_cast high.trans (low.trans (Nat.cast_le.mpr card)))

end DimensionGrowth.FunctionFieldTsen
