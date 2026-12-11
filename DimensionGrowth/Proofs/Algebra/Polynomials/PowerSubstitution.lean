/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationHeights
import Mathlib.Algebra.Polynomial.BigOperators

/-! Kronecker substitution on a bounded-degree polynomial. The original
coefficients occur separately at their base-b exponents. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def powerIndex {n : ℕ} (b : ℕ) (e : Fin n → ℕ) : ℕ := ∑ i, e i * b^i.val

theorem powerIndex_inj {b n : ℕ} (hb : 0 < b) (e f : Fin n → ℕ)
    (he : ∀ i, e i < b) (hf : ∀ i, f i < b) (eq : powerIndex b e = powerIndex b f) : e = f := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    have step (v : Fin (n+1) → ℕ) : powerIndex b v = v 0 + b * powerIndex b (v ∘ Fin.succ) := by
      simp only [powerIndex,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,
        Finset.mul_sum,Function.comp_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [step,step] at eq
    have h0 : e 0 = f 0 := by
      simpa [Nat.mod_eq_of_lt (he 0),Nat.mod_eq_of_lt (hf 0)] using congrArg (· % b) eq
    rw [h0,Nat.add_left_cancel_iff,mul_left_cancel_iff_of_pos hb] at eq
    have tail := ih _ _ (fun i ↦ he i.succ) (fun i ↦ hf i.succ) eq
    exact funext (Fin.cases h0 (congrFun tail))

def powerSubstitution {k : Type*} [Field k] {n : ℕ} (b : ℕ) : Poly k n →+* Polynomial k :=
  eval₂Hom Polynomial.C fun i ↦ Polynomial.X ^ b^i.val

private theorem powerSubstitution_expansion {k : Type*} [Field k] {n : ℕ} (b : ℕ) (F : Poly k n) :
    powerSubstitution b F = ∑ e ∈ F.support, Polynomial.C (F.coeff e) * Polynomial.X ^ powerIndex b e := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [powerSubstitution,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),powerIndex]
  simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,mul_comm (b ^ _) _]

private theorem digitSum_le {k : Type*} [Field k] {n : ℕ} {F : Poly k n}
    {e : Fin n →₀ ℕ} (he : e ∈ F.support) : ∑ i, e i ≤ F.totalDegree := by
  simpa only [Finsupp.sum_fintype e (fun _ j ↦ j) (fun _ ↦ rfl)] using le_totalDegree he

theorem powerIndex_le_of_mem_support {k : Type*} [Field k] {n b : ℕ} (one : 1 ≤ b)
    (F : Poly k n) {e : Fin n →₀ ℕ} (he : e ∈ F.support) : powerIndex b e ≤ F.totalDegree*b^n := calc
  _ ≤ ∑ i, e i * b^n := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right one i.isLt.le)
  _ ≤ _ := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (digitSum_le he)

theorem powerSubstitution_degree {k : Type*} [Field k] {n b : ℕ} (one : 1 ≤ b) (F : Poly k n) :
    (powerSubstitution b F).natDegree ≤ F.totalDegree*b^n := by
  rw [powerSubstitution_expansion]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he ↦
    (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_X_pow_le _).trans (powerIndex_le_of_mem_support one F he))

theorem powerSubstitution_coeff {k : Type*} [Field k] {n b : ℕ} (F : Poly k n) (hb : F.totalDegree < b)
    {e : Fin n →₀ ℕ} (he : e ∈ F.support) : (powerSubstitution b F).coeff (powerIndex b e) = F.coeff e := by
  classical
  have digit {s : Fin n →₀ ℕ} (hs : s ∈ F.support) (i : Fin n) : s i < b :=
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (digitSum_le hs)).trans_lt hb
  rw [powerSubstitution_expansion,Polynomial.finsetSum_coeff,Finset.sum_eq_single e]
  · simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  · intro s hs ne
    have ni : powerIndex b s ≠ powerIndex b e := fun eq ↦ ne
      (DFunLike.coe_injective (powerIndex_inj (Nat.zero_lt_of_lt hb) _ _ (digit hs) (digit he) eq))
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Ne.symm ni]
  · exact fun h ↦ (h he).elim

theorem powerSubstitution_ne_zero {k : Type*} [Field k] {n b : ℕ} (F : Poly k n) (hb : F.totalDegree < b)
    (nz : F ≠ 0) : powerSubstitution b F ≠ 0 := by
  obtain ⟨e,ne⟩ := exists_coeff_ne_zero nz
  intro zero
  exact ne (by rw [← powerSubstitution_coeff F hb (mem_support_iff.mpr ne),zero,Polynomial.coeff_zero])

theorem powerSubstitution_eval {k : Type*} [Field k] {n b : ℕ} (F : Poly k n) (t : k) :
    (powerSubstitution b F).eval t = eval (fun i ↦ t ^ b^i.val) F := by
  change Polynomial.evalRingHom t (eval₂Hom _ _ F) = _
  rw [map_eval₂Hom]
  have base : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := RingHom.ext fun _ ↦ by simp
  rw [base]
  simp

end DimensionGrowth
