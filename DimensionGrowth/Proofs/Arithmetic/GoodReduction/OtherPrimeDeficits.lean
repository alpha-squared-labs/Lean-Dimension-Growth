/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.SmoothResidueMinors
import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.SurfaceDeficit

/-! The curve and surface precision sums at an unprescribed prime in the strong coefficient-height cutoff.
The parameter A bounds the number of smooth classes. The loss per omitted
row is at most m/A on curves and sqrt(2m/A) on surfaces. -/

public noncomputable section
namespace DimensionGrowth

private theorem residueDeficit_sum (m u c J : ℕ) (b : ℕ → ℕ) {A : ℝ} (classes : (c:ℝ) ≤ A) :
    (J:ℝ)*m - J*u - A*(∑ h ∈ Finset.range J, (b h:ℝ)) ≤
      ((∑ h ∈ Finset.range J, (m-(u+c*b h)) : ℕ) : ℝ) := by
  rw [Nat.cast_sum,Finset.mul_sum]
  have lower (h : ℕ) : (m:ℝ)-u-A*b h ≤ ((m-(u+c*b h):ℕ):ℝ) := by
    have bound : m ≤ (m-(u+c*b h))+(u+c*b h) := le_tsub_add
    have realBound : (m:ℝ) ≤ ((m-(u+c*b h):ℕ):ℝ)+(u+c*b h) := by exact_mod_cast bound
    linarith [mul_le_mul_of_nonneg_right classes (Nat.cast_nonneg (b h) : (0:ℝ) ≤ b h)]
  have sum := Finset.sum_le_sum (s := Finset.range J) (fun h _ ↦ lower h)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using sum

private theorem firstJetSum (J : ℕ) : (∑ h ∈ Finset.range J, ((h+1:ℕ):ℝ)) = (J:ℝ)*(J+1)/2 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

/-- Truncate the curve precisions at the integer part of the average
number of rows per allowed class, before any singular rows are removed. -/
theorem curveResidue_deficit (m u c : ℕ) {A : ℝ} (pos : 0 < A) (classes : (c:ℝ) ≤ A) :
    let s := (m:ℝ)/A
    ⌊m*s/2-u*s-2*m⌋₊ ≤ ∑ h ∈ Finset.range ⌊s⌋₊, (m-(u+c*(h+1))) := by
  intro s
  let J := ⌊s⌋₊
  have ms : A*s = m := by dsimp [s]; field_simp
  have nonneg : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) pos.le
  have upper : (J:ℝ) ≤ s := Nat.floor_le nonneg
  have lower : s-1 ≤ (J:ℝ) := by have := Nat.lt_floor_add_one s; dsimp [J]; linarith
  apply Nat.floor_le_of_le
  refine le_trans ?_ (residueDeficit_sum m u c J (fun h ↦ h+1) classes)
  rw [firstJetSum]
  have box : (J:ℝ)*(J+1) ≤ s*(s+1) := by gcongr
  have cost := mul_le_mul_of_nonneg_left box pos.le
  have exactCost : A*(s*(s+1)) = m*(s+1) := by rw [← mul_assoc,ms]
  rw [exactCost] at cost
  linarith [mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg u : (0:ℝ) ≤ u)]

/-- Two free parameters give the leading term (2/3)m sqrt(2m/A).
The estimate still applies when many or all rows have been discarded. -/
theorem surfaceResidue_deficit (m u c : ℕ) {A : ℝ} (pos : 0 < A) (classes : (c:ℝ) ≤ A) :
    let s := Real.sqrt (2*m/A)
    ⌊2/3*m*s-u*s-3*m⌋₊ ≤ ∑ h ∈ Finset.range ⌊s⌋₊, (m-(u+c*(h+2).choose 2)) := by
  intro s
  let J := ⌊s⌋₊
  have nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have ms : A*s^2 = 2*m := by
    dsimp [s]
    rw [Real.sq_sqrt (div_nonneg (by positivity) pos.le)]
    field_simp
  have upper : (J:ℝ) ≤ s := Nat.floor_le nonneg
  have lower : s-1 ≤ (J:ℝ) := by have := Nat.lt_floor_add_one s; dsimp [J]; linarith
  apply Nat.floor_le_of_le
  by_cases unit : 1 ≤ s
  swap
  · refine le_trans ?_ (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge unit) (Nat.cast_nonneg m : (0:ℝ) ≤ m),
      mul_nonneg (Nat.cast_nonneg u : (0:ℝ) ≤ u) nonneg]
  refine le_trans ?_ (residueDeficit_sum m u c J (fun h ↦ (h+2).choose 2) classes)
  rw [surfaceJet_generatorSum]
  have box : (J:ℝ)*(J+1)*(J+2) ≤ s*(s+1)*(s+2) := by gcongr
  have pol : s*(s+1)*(s+2) ≤ s^3+5*s^2 := by nlinarith [mul_nonneg nonneg (sub_nonneg.mpr unit)]
  have cost := mul_le_mul_of_nonneg_left (box.trans pol) pos.le
  have exactCost : A*(s^3+5*s^2) = 2*m*s+10*m := by linear_combination (s+5)*ms
  rw [exactCost] at cost
  linarith [mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg u : (0:ℝ) ≤ u)]

end DimensionGrowth
