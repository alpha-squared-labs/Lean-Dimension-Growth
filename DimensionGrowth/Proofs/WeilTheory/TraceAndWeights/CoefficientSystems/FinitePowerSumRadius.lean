/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! A bound on the power sums in all positive degrees bounds each
individual inverse root. Finite differences isolate an inverse root,
with its multiplicity intact. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

private theorem filteredPowerSumBound {ι : Type*} [Fintype ι] (z : ι → ℂ)
    {R C : ℝ} (positive : 0<R) (nonneg : 0≤C)
    (bound : ∀ n : ℕ, 0<n → ‖∑ i, z i^n‖≤C*R^n) (S : Finset ℂ) :
    ∃ D≥(0:ℝ), ∀ n : ℕ, 0<n → ‖∑ i, (∏ b∈S,(z i-b))*z i^n‖≤D*R^n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨C,nonneg,by simpa only [Finset.prod_empty,one_mul] using bound⟩
  | insert b S hb ih =>
    obtain ⟨D,dp,old⟩ := ih
    refine ⟨D*(R+‖b‖),by positivity,fun n hn ↦ ?_⟩
    let w (i) := ∏ a∈S,(z i-a)
    have eq : (∑ i, (∏ a∈insert b S,(z i-a))*z i^n) =
        (∑ i,w i*z i^(n+1))-b*∑ i,w i*z i^n := by
      simp only [Finset.prod_insert hb,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [w]
      ring
    rw [eq]
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    exact (add_le_add (old _ (by omega)) (mul_le_mul_of_nonneg_left (old n hn) (norm_nonneg _))).trans_eq (by ring)

/-- A single, possibly nonsharp C that bounds all the extension power
sums suffices to bound every inverse root by R. Repetitions are allowed. -/
theorem finitePowerSum_rootRadius {ι : Type*} [Fintype ι] (z : ι → ℂ) {C R : ℝ}
    (positive : 0<R) (bound : ∀ n : ℕ, 0<n → ‖∑ i, z i^n‖≤C*R^n) (i : ι) : ‖z i‖≤R := by
  let α := z i
  let S := (Finset.univ.image z).erase α
  let I := Finset.univ.filter (fun j ↦ z j=α)
  let a := (I.card:ℂ)*∏ b∈S,(α-b)
  have ni : 0<I.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have na : a≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr ni.ne') (Finset.prod_ne_zero_iff.mpr
    (fun b hb ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
  have coeff := norm_pos_iff.mpr na
  have cp : 0≤C := by
    have h := (norm_nonneg _).trans (bound 1 Nat.one_pos)
    rw [pow_one] at h
    exact nonneg_of_mul_nonneg_left h positive
  obtain ⟨D,dp,filter⟩ := filteredPowerSumBound z positive cp bound S
  have estimate (n : ℕ) (pos : 0<n) : ‖a‖*‖α‖^n≤D*R^n := by
    have eq : (∑ j, (∏ b∈S,(z j-b))*z j^n)=a*α^n := by
      calc
        _ = ∑ j, if z j=α then (∏ b∈S,(α-b))*α^n else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases same : z j=α
          · rw [same,ite_eq_left rfl]
          · have mem : z j∈S := Finset.mem_erase.mpr ⟨same,Finset.mem_image_of_mem z (Finset.mem_univ _)⟩
            rw [ite_eq_right same,Finset.prod_eq_zero mem (sub_self _),zero_mul]
        _ = a*α^n := by
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_assoc]
    have h := filter n pos
    rwa [eq,norm_mul,norm_pow] at h
  by_contra! large
  have one : 1<‖α‖/R := (one_lt_div positive).mpr large
  obtain ⟨n,tooBig⟩ := pow_unbounded_of_one_lt (D/‖a‖+1) one
  have positiveN : 0<n := by
    by_contra! zero
    rw [show n=0 by omega,pow_zero] at tooBig
    linarith only [tooBig,div_nonneg dp coeff.le]
  have lim : (‖α‖/R)^n≤D/‖a‖ := by
    rw [div_pow,div_le_div_iff₀ (pow_pos positive _) coeff]
    simpa only [mul_comm] using estimate n positiveN
  linarith only [lim,tooBig]

/-- The exact linear factor in the first power sum is the number of
inverse roots, regardless of the constant in the initial estimates. -/
theorem finitePowerSum_sharpFirst {ι : Type*} [Fintype ι] (z : ι → ℂ) {C R : ℝ}
    (positive : 0<R) (bound : ∀ n : ℕ, 0<n → ‖∑ i, z i^n‖≤C*R^n) :
    ‖∑ i, z i‖≤(Fintype.card ι:ℝ)*R := by
  apply (norm_sum_le ..).trans
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ finitePowerSum_rootRadius z positive bound i)

end DimensionGrowth
