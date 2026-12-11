/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The height of the last difference space in the regular quotient count in eight effective
variables. The active polar is tested at height O(J_A). The coarser bound uses no minimum in the
quotient by the vertex and suffices for all four rank pairs. -/

public section
namespace DimensionGrowth

theorem pencilRoot_heightBudget {b r s : ℕ} {D T A S H R E B : ℝ}
    (hD : 1≤D) (hT : 0<T) (hA : 0<A) (hS : 0<S) (hH : 0<H) (hR : 0<R) (hE : 0<E) (hB : 1≤B)
    (cutoff : T≤B^(19/25:ℝ)) (large : B^2≤A)
    (ranks : (b=4 ∧ r=3 ∧ s=0) ∨ (b=5 ∧ ((r=4 ∧ s=0) ∨ (r=3 ∧ (s=0 ∨ s=1)))))
    (first : H^(b-1)*A^2≤D*T^b*S^2) (second : R^2*S^(r-2)≤D*T^r*H^r)
    (same : s=0 → E=R) (last : s=1 → E^2*H≤D*T*R^2)
    (polar : S≤D*T*A ∨ b=5 ∧ (H^2≤D*T*A ∨ S^2≤D*T*A*H^2)) :
    E≤D^8*B^(if b=4 then 3 else 2 : ℕ) := by
  have pd := zero_lt_one.trans_le hD
  have pb := zero_lt_one.trans_le hB
  have lT := Real.log_le_log hT cutoff
  have lA := Real.log_le_log (pow_pos pb _) large
  have l₁ := Real.log_le_log (mul_pos (pow_pos hH _) (pow_pos hA _)) first
  have l₂ := Real.log_le_log (mul_pos (pow_pos hR _) (pow_pos hS _)) second
  have lD := Real.log_nonneg hD
  have lB := Real.log_nonneg hB
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_rpow] at lT lA l₁ l₂
  norm_num at lA
  have l₃ (e : s=1) : 2*Real.log E+Real.log H≤Real.log D+Real.log T+2*Real.log R := by
    have h := Real.log_le_log (mul_pos (pow_pos hE _) hH) (last e)
    simpa (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_ofNat] using h
  apply (Real.log_le_log_iff hE (mul_pos (pow_pos pd _) (pow_pos pb _))).mp
  rw [Real.log_mul (pow_pos pd _).ne' (pow_pos pb _).ne',Real.log_pow,Real.log_pow]
  rcases ranks with ⟨rfl,rfl,rfl⟩ | ⟨rfl,(⟨rfl,rfl⟩ | ⟨rfl,(rfl|rfl)⟩)⟩
  · have p := polar.resolve_right (fun h ↦ by omega)
    have lp := Real.log_le_log hS p
    rw [same rfl]
    simp (disch := positivity) only [Real.log_mul] at lp
    norm_num at l₁ l₂ ⊢
    linarith only [lD,lB,lT,lA,l₁,l₂,lp]
  · rw [same rfl]
    norm_num at l₁ l₂ ⊢
    linarith only [lD,lB,lT,lA,l₁,l₂]
  · rw [same rfl]
    norm_num at l₁ l₂ ⊢
    rcases polar with p | ⟨_,p|p⟩
    · have lp := Real.log_le_log hS p
      simp (disch := positivity) only [Real.log_mul] at lp
      linarith only [lD,lB,lT,lA,l₁,l₂,lp]
    · have lp := Real.log_le_log (pow_pos hH 2) p
      simp (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_ofNat] at lp
      linarith only [lD,lB,lT,lA,l₁,l₂,lp]
    · have lp := Real.log_le_log (pow_pos hS 2) p
      simp (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_ofNat] at lp
      linarith only [lD,lB,lT,lA,l₁,l₂,lp]
  · have l := l₃ rfl
    norm_num at l₁ l₂ ⊢
    linarith only [lD,lB,lT,lA,l₁,l₂,l]

end DimensionGrowth
