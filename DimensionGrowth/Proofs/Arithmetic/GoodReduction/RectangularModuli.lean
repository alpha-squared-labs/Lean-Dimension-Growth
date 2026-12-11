/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A bounded list of rational primes for the rectangular box argument.
All candidates are fixed before the integral pivot coordinate is chosen. -/

public noncomputable section
namespace DimensionGrowth

/-- A list of fixed length in [X,CX] avoids every individual nonzero
integer of size at most B^A once X ≥ B^γ. Only Bertrand's postulate
over the rational integers is needed. -/
theorem rectangularPrimeList (A γ : ℝ) (hγ : 0 < γ) :
    ∃ L : ℕ, ∃ C ≥ (1 : ℝ), ∀ B X : ℝ, 2 ≤ B → B^γ ≤ X →
      ∃ p : Fin L → ℕ, (∀ i, (p i).Prime ∧ X ≤ p i ∧ (p i : ℝ) ≤ C*X) ∧
        ∀ N : ℕ, N ≠ 0 → (N:ℝ) ≤ B^A → ∃ i, ¬p i ∣ N := by
  classical
  let L := ⌈A/γ⌉₊+1
  have gap : A < γ*(L:ℝ) := by
    have h : A/γ < (L:ℝ) := (Nat.le_ceil _).trans_lt (by dsimp [L]; push_cast; linarith)
    simpa [mul_comm] using (div_lt_iff₀ hγ).mp h
  refine ⟨L,4*(2:ℝ)^L,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)),?_⟩
  intro B X hb hx
  have one : 1 ≤ X := (Real.one_le_rpow (by linarith : 1 ≤ B) hγ.le).trans hx
  let n := ⌈X⌉₊
  have pn : 0 < n := Nat.ceil_pos.mpr (zero_lt_one.trans_le one)
  have cap : (n:ℝ) ≤ 2*X := (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans (by linarith)
  choose p prime lower upper using fun i : Fin L ↦
    Nat.exists_prime_lt_and_le_two_mul (2^i.val*n) (Nat.mul_pos (by positivity) pn).ne'
  have strict : StrictMono p := by
    intro i j less
    have power : 2 * (2^i.val*n) ≤ 2^j.val*n := by
      rw [← mul_assoc, ← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) less)
    exact ((upper i).trans power).trans_lt (lower j)
  have low (i : Fin L) : X ≤ (p i:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^i.val)).trans (lower i).le)
  refine ⟨p,fun i ↦ ⟨prime i,low i,?_⟩,?_⟩
  · have size : (p i:ℝ) ≤ 2*((2:ℝ)^i.val*n) := by exact_mod_cast upper i
    calc
      _ ≤ 2*((2:ℝ)^L*(2*X)) := size.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) i.isLt.le) cap (Nat.cast_nonneg _) (by positivity)) (by norm_num))
      _ = _ := by ring
  · intro N nz size
    by_contra! all
    let P := Finset.univ.image p
    have div : (∏ q ∈ P, q) ∣ N := Finset.prod_primes_dvd N
      (fun q hq ↦ by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq; exact (prime i).prime)
      (fun q hq ↦ by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq; exact all i)
    have prod : (∏ i, p i) ≤ N := by
      simpa only [P,Finset.prod_image strict.injective.injOn] using Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div
    have powLe : X^L ≤ (N:ℝ) := calc
      _ = ∏ _i : Fin L, X := (Fin.prod_const ..).symm
      _ ≤ ∏ i, (p i:ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans one) (fun i _ ↦ low i)
      _ ≤ _ := by exact_mod_cast prod
    have more := Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < B) gap
    rw [Real.rpow_mul_natCast (by linarith : 0 ≤ B)] at more
    exact more.not_ge ((pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hx L).trans (powLe.trans size))

end DimensionGrowth
