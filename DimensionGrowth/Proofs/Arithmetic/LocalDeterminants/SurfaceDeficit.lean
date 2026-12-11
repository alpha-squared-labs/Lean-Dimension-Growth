/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFiltration
import Mathlib.Algebra.BigOperators.Intervals

/-! Summation of the two choices of tangent power in the cubic surface
filtration. The cut points are integral even when the original degree is odd. -/

public noncomputable section
open scoped BigOperators
namespace DimensionGrowth

/-- Use the even degree `2*(t/2)` for selecting precisions. The matrix
continues to have its original degree `t` and its original number of rows. -/
@[expose] def surfaceWeight (t j : ℕ) := 2*(j-3*(t/2))

@[expose] def surfaceGeneratorCount (t j : ℕ) :=
  let w := surfaceWeight t j
  cubicPieceRank t - cubicPieceRank (t-w) + (j-2*w+1).choose 2

theorem surfaceWeight_admissible {t j : ℕ} (hj : j ≤ 4*(t/2)) :
    surfaceWeight t j ≤ t ∧ 2*surfaceWeight t j ≤ j := by
  dsimp [surfaceWeight]
  omega

private theorem cubicRank_mono : Monotone cubicPieceRank := by
  intro a b hab
  dsimp [cubicPieceRank]
  gcongr

private theorem cubicRank_real (t : ℕ) :
    2*(cubicPieceRank t : ℝ) = 3*(t:ℝ)*(t+1)+2 := by exact_mod_cast cubicPieceRank_twice t

private theorem choose_two_real (q : ℕ) :
    2*((q+1).choose 2 : ℝ) = (q:ℝ)*(q+1) := by
  have he : 2*((q+1).choose 2) = q*(q+1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (q+1) q,
      Nat.mul_div_cancel' q.two_dvd_mul_add_one]
  exact_mod_cast he

/-- The total number of two-parameter Taylor generators up to precision n. -/
theorem surfaceJet_generatorSum (n : ℕ) :
    (∑ r ∈ Finset.range n, ((r+2).choose 2 : ℝ)) = (n:ℝ)*(n+1)*(n+2)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    have he := choose_two_real (n+1)
    push_cast at he
    linarith only [show 2*((n+2).choose 2 : ℝ) = ((n:ℝ)+1)*(n+1+1) from he]

private theorem sum_second_rows (n : ℕ) :
    (∑ l ∈ Finset.range n, (3*(l:ℝ)*(l+1)/2+1)) = ((n:ℝ)^3+n)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private theorem row_deficit (t j : ℕ) :
    (cubicPieceRank (t-surfaceWeight t j):ℝ) - ((j-2*surfaceWeight t j+1).choose 2 : ℝ) ≤
      ((cubicPieceRank t - surfaceGeneratorCount t j : ℕ) : ℝ) := by
  have hm := cubicRank_mono (Nat.sub_le t (surfaceWeight t j))
  have h : cubicPieceRank (t-surfaceWeight t j) ≤ (cubicPieceRank t - surfaceGeneratorCount t j) +
      (j-2*surfaceWeight t j+1).choose 2 := by dsimp [surfaceGeneratorCount]; omega
  linarith only [show (cubicPieceRank (t-surfaceWeight t j):ℝ) ≤
    ((cubicPieceRank t - surfaceGeneratorCount t j : ℕ) : ℝ) +
      ((j-2*surfaceWeight t j+1).choose 2 : ℝ) by exact_mod_cast h]

/-- The two ranges of precisions yield the full coefficient `7/4` in the
original degree, with the explicit quadratic error `12*t^2`. -/
theorem surfaceJet_deficit (t : ℕ) (ht : 4 ≤ t) :
    ⌊7*(t:ℝ)^3/4-12*t^2⌋₊ ≤
      ∑ r ∈ Finset.range (4*(t/2)), (cubicPieceRank t-surfaceGeneratorCount t (r+1)) := by
  let h := t/2
  let D (r : ℕ) : ℝ := (cubicPieceRank t - surfaceGeneratorCount t (r+1) : ℕ)
  have hlo : 2*h ≤ t := by dsimp [h]; omega
  have hhi : t ≤ 2*h+1 := by dsimp [h]; omega
  have first (r : ℕ) (hr : r < 3*h) : (cubicPieceRank (2*h):ℝ)-((r+2).choose 2 : ℝ) ≤ D r := by
    have hw : surfaceWeight t (r+1) = 0 := by dsimp [surfaceWeight, h] at *; omega
    have he := row_deficit t (r+1)
    simp only [hw, Nat.mul_zero, Nat.sub_zero] at he
    exact (sub_le_sub_right (Nat.cast_le.mpr (cubicRank_mono hlo)) _).trans he
  have second (r : ℕ) (hr : r < h) :
      3*((h-1-r : ℕ):ℝ)*(((h-1-r : ℕ):ℝ)+1)/2+1 ≤ D (3*h+r) := by
    let l := h-1-r
    let j := 3*h+r+1
    have hw : surfaceWeight t j = 2*(r+1) := by dsimp [surfaceWeight, j, h]; omega
    have hq : j-2*surfaceWeight t j = 3*l := by dsimp [l, j] at *; omega
    have hsmall : 2*l ≤ t-surfaceWeight t j := by dsimp [l]; omega
    have he := row_deficit t j
    rw [hq] at he
    have hmono : (cubicPieceRank (2*l):ℝ) ≤ cubicPieceRank (t-surfaceWeight t j) :=
      Nat.cast_le.mpr (cubicRank_mono hsmall)
    have hm := cubicRank_real (2*l)
    have hc := choose_two_real (3*l)
    push_cast at hm hc
    change 3*(l:ℝ)*(l+1)/2+1 ≤ ((cubicPieceRank t-surfaceGeneratorCount t j : ℕ):ℝ)
    linarith
  apply Nat.floor_le_of_le
  rw [Nat.cast_sum, show 4*(t/2) = 3*h+h by dsimp [h]; omega]
  change _ ≤ ∑ r ∈ Finset.range (3*h+h), D r
  rw [Finset.sum_range_add]
  have h₁ := Finset.sum_le_sum (s := Finset.range (3*h)) (fun r hr ↦ first r (Finset.mem_range.mp hr))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, surfaceJet_generatorSum] at h₁
  have h₂ := Finset.sum_le_sum (s := Finset.range h) (fun r hr ↦ second r (Finset.mem_range.mp hr))
  rw [Finset.sum_range_reflect (fun l ↦ 3*(l:ℝ)*(l+1)/2+1) h, sum_second_rows] at h₂
  have hm := cubicRank_real (2*h)
  push_cast at h₁ hm
  have sumBound : 14*(h:ℝ)^3 ≤
      ∑ r ∈ Finset.range (3*h), D r + ∑ r ∈ Finset.range h, D (3*h+r) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ h by positivity) (sq_nonneg (h:ℝ)),
      congrArg (fun z : ℝ ↦ z*h) hm]
  apply le_trans _ sumBound
  have hlo' : 2*(h:ℝ) ≤ t := by exact_mod_cast hlo
  have hhi' : (t:ℝ) ≤ 2*h+1 := by exact_mod_cast hhi
  have hh : (2:ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by dsimp [h]; omega)
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg t : (0:ℝ) ≤ t) hhi' 3,
    pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*h) hlo' 2, sq_nonneg ((h:ℝ)-1)]

end DimensionGrowth
