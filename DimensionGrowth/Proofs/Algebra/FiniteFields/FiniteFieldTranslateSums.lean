/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import Mathlib.Tactic

/-! Additive translates turn a uniform one-sided point bound into
cancellation for the original additive character. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

/-- If an additive endomorphism kills one, a nonzero scalar multiple of its
image lies in the kernel of the chosen nontrivial character. -/
theorem finiteField_annihilatingFrequency (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (L : k →+ k)
    (unit : L 1=0) : ∃ u : k, u≠0 ∧ ∀ y, ψ (u*L y)=1 := by
  let q := Fintype.card k
  let V := Finset.univ.filter (fun y : k ↦ L y=0)
  have two : 2 ≤ V.card := by
    have sub : ({0,1} : Finset k) ⊆ V := by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [V,unit]
    simpa using Finset.card_le_card sub
  by_contra! fail
  have row (u : k) : ∑ y : k, ψ (u*L y) = if u=0 then (q:ℂ) else 0 := by
    by_cases zero : u=0
    · simp [zero,q]
    · rw [ite_eq_right zero]
      let φ := (ψ.mulShift u).compAddMonoidHom L
      apply (AddChar.sum_eq_zero_iff_ne_zero (ψ:=φ)).mpr
      obtain ⟨y,witness⟩ := fail u zero
      exact fun h ↦ witness (congrArg (fun θ : AddChar k ℂ ↦ θ y) h)
  have total : ∑ u : k, ∑ y : k, ψ (u*L y) = (q:ℂ) := by simp only [row]; simp
  have col (y : k) : ∑ u : k, ψ (u*L y) = if L y=0 then (q:ℂ) else 0 := by
    simpa only [Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift (L y) (AddChar.IsPrimitive.of_ne_one nt)
  rw [Finset.sum_comm] at total
  simp_rw [col] at total
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at total
  change (V.card:ℂ)*(q:ℂ)=q at total
  have qpos : 0<q := Fintype.card_pos
  have eq : (V.card:ℂ)=1 := mul_right_cancel₀ (show (q:ℂ)≠0 by exact_mod_cast qpos.ne')
    (total.trans (one_mul _).symm)
  have : V.card=1 := by exact_mod_cast eq
  omega

/-- If each translated fibre has size at most q+B, summing the
nonnegative deficits against the character gives B plus the number of
deleted source points. -/
theorem finiteField_translatePhase_bound (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (S : Finset k) (f v : k → k) (kill : ∀ y, ψ (v y)=1) (B : ℝ)
    (bound : ∀ t : k, ((Finset.univ ×ˢ S).filter (fun w : k×k ↦ f w.2-v w.1=t)).card ≤
      (Fintype.card k : ℝ)+B) :
    ‖∑ x ∈ S, ψ (f x)‖ ≤ (Fintype.card k : ℝ)+B-S.card := by
  let q : ℝ := Fintype.card k
  let X := (Finset.univ : Finset k) ×ˢ S
  let h (w : k×k) := f w.2 - v w.1
  let F (t : k) := X.filter (fun w ↦ h w=t)
  let gap (t : k) := q+B-(F t).card
  have nonneg (t) : 0 ≤ gap t := sub_nonneg.mpr (bound t)
  have mass : (∑ t : k, (F t).card) = Fintype.card k * S.card := by
    simpa only [F,X,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_product,Finset.card_univ]
      using Finset.sum_fiberwise X h (fun _ ↦ (1:ℕ))
  have loss : (∑ t : k, gap t) = q*(q+B-S.card) := by
    simp only [gap,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ←Nat.cast_sum,mass,Nat.cast_mul,q,mul_sub]
  have weighted : (∑ t : k, ((F t).card:ℂ)*ψ t) = (q:ℂ)*∑ x ∈ S, ψ (f x) := by
    calc
      _ = ∑ w ∈ X, ψ (h w) := by
        simpa only [F,Finset.sum_const,nsmul_eq_mul] using Finset.sum_fiberwise' X h ψ
      _ = _ := by
        simp only [X,Finset.sum_product,h,AddChar.map_sub_eq_div,kill,div_one,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul,q,Complex.ofReal_natCast]
  have deficit : (∑ t : k, (gap t:ℂ)*ψ t) = -((q:ℂ)*∑ x ∈ S, ψ (f x)) := by
    simp only [gap,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,
      AddChar.sum_eq_zero_iff_ne_zero.mpr nt,mul_zero,zero_sub,Complex.ofReal_natCast,weighted]
  have norm := norm_sum_le Finset.univ (fun t : k ↦ (gap t:ℂ)*ψ t)
  rw [deficit,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤q from Nat.cast_nonneg _)] at norm
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (nonneg _),AddChar.norm_apply,mul_one,loss] at norm
  exact le_of_mul_le_mul_left norm (Nat.cast_pos.mpr (Fintype.card_pos (α:=k)))

end DimensionGrowth
