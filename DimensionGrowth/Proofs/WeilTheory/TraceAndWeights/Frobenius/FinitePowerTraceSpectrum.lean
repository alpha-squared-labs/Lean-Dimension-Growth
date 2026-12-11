/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiEulerPowerTraces

/-! Positive moments determine the multiplicities of a finite complex
spectrum with no zero terms. This also compares spectra after passage to
a finite extension, where different powers can coincide. -/
@[expose] public noncomputable section
open scoped Classical
open Polynomial
namespace DimensionGrowth
universe u
variable {I J : Type u} [Fintype I] [Fintype J] {a : I → ℂ} {b : J → ℂ}

/-- Equality of all positive power traces gives equality of multiplicities
at every nonzero scalar. -/
theorem powerTraces_fiber_card (moments : ∀ n : ℕ, ∑ i, a i^(n+1) = ∑ j, b j^(n+1))
    {v : ℂ} (hv : v ≠ 0) :
    (Finset.univ.filter (fun i ↦ a i = v)).card = (Finset.univ.filter (fun j ↦ b j = v)).card := by
  classical
  have test (P : ℂ[X]) : ∑ i, a i * P.eval (a i) = ∑ j, b j * P.eval (b j) := by
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => simp only [eval_add,mul_add,Finset.sum_add_distrib,hp,hq]
    | monomial n c =>
      simp only [eval_monomial,show ∀ z : ℂ, z*(c*z^n) = z^(n+1)*c from fun z ↦ by ring,
        ←Finset.sum_mul,moments]
  let s := (Finset.univ.image a ∪ Finset.univ.image b).erase v
  let P : ℂ[X] := ∏ z ∈ s, (X - C z)
  have evalP (z : ℂ) : P.eval z = ∏ u ∈ s, (z-u) := by simp [P,Polynomial.eval_prod]
  have pv : P.eval v ≠ 0 := by
    rw [evalP]
    exact Finset.prod_ne_zero_iff.mpr fun z hz ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm
  have calcSum {T : Type u} [Fintype T] (f : T → ℂ) (covers : ∀ x, f x ≠ v → f x ∈ s) :
      (∑ x, f x * P.eval (f x)) = ((Finset.univ.filter (fun x ↦ f x = v)).card : ℂ)*(v*P.eval v) := by
    have term (x : T) : f x * P.eval (f x) = if f x = v then v*P.eval v else 0 := by
      split_ifs with h
      · rw [h]
      · have zero : P.eval (f x) = 0 := by
          rw [evalP]
          exact Finset.prod_eq_zero (covers x h) (sub_self _)
        rw [zero,mul_zero]
    simp_rw [term]
    rw [←Finset.sum_filter]
    simp
  have eq := test P
  rw [calcSum a (fun i hi ↦ Finset.mem_erase.mpr ⟨hi,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩),
    calcSum b (fun j hj ↦ Finset.mem_erase.mpr ⟨hj,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)] at eq
  exact_mod_cast mul_right_cancel₀ (mul_ne_zero hv pv) eq

/-- If all entries are nonzero, equal positive power traces give equal
cardinalities, counting repetitions even after raising eigenvalues to powers. -/
theorem powerTraces_card (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (moments : ∀ n : ℕ, ∑ i, a i^(n+1) = ∑ j, b j^(n+1)) : Fintype.card I = Fintype.card J := by
  let z : I ⊕ J → ℂ := Sum.elim a b
  let w : I ⊕ J → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have h := BettiPhaseGraph.powerTrace_mass_zero Finset.univ z w
    (fun ij _ ↦ by cases ij with | inl i => exact ha i | inr j => exact hb j) (fun n ↦ by
      simp [z,w,Fintype.sum_sum_type,moments])
  simp only [w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,mul_neg,←sub_eq_add_neg,sub_eq_zero] at h
  exact_mod_cast h

end DimensionGrowth
