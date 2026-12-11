/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Reductions

/-! The rank determinant and binary discriminant on the same rational flag
give the height bound in the squarefree binary case of a large ternary quadratic block. -/

public noncomputable section
namespace DimensionGrowth

private theorem eliminateHyperplaneHeight {r c t a s h : ℝ} (hr : 5 ≤ r)
    (hc : 1 ≤ c) (ht : 0 < t) (ha : 0 < a) (hs : 0 < s) (hh : 0 < h)
    (determinant : a * h ^ (r/2) ≤ c * t ^ (r/2) * s)
    (discriminant : s ≤ c * t ^ (2/3 : ℝ) * h) :
    s ≤ c^3 * t ^ (5*r/(3*(r-2))) * a ^ (-2/(r-2)) := by
  have pc := zero_lt_one.trans_le hc
  have hd := Real.log_le_log (mul_pos ha (Real.rpow_pos_of_pos hh _)) determinant
  have hb := Real.log_le_log hs discriminant
  rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hh _).ne',
    Real.log_mul (mul_pos pc (Real.rpow_pos_of_pos ht _)).ne' hs.ne',
    Real.log_mul pc.ne' (Real.rpow_pos_of_pos ht _).ne', Real.log_rpow hh, Real.log_rpow ht] at hd
  rw [Real.log_mul (mul_pos pc (Real.rpow_pos_of_pos ht _)).ne' hh.ne',
    Real.log_mul pc.ne' (Real.rpow_pos_of_pos ht _).ne', Real.log_rpow ht] at hb
  have rankPos : 0 < r-2 := by linarith
  have combined : (r-2) * Real.log s ≤
      (r+2) * Real.log c + (5*r/3) * Real.log t - 2 * Real.log a := by
    nlinarith only [hd, mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ r)]
  have constants : (r+2)*Real.log c ≤ (r-2)*(3*Real.log c) := by
    nlinarith only [mul_nonneg (show 0 ≤ r-4 by linarith) (Real.log_nonneg hc)]
  apply (Real.log_le_log_iff hs (mul_pos (mul_pos (pow_pos pc _) (Real.rpow_pos_of_pos ht _))
    (Real.rpow_pos_of_pos ha _))).mp
  rw [Real.log_mul (mul_pos (pow_pos pc _) (Real.rpow_pos_of_pos ht _)).ne'
      (Real.rpow_pos_of_pos ha _).ne',
    Real.log_mul (pow_pos pc _).ne' (Real.rpow_pos_of_pos ht _).ne', Real.log_pow,
    Real.log_rpow ht, Real.log_rpow ha]
  calc
    Real.log s ≤ ((r-2)*(3*Real.log c) + (5*r/3)*Real.log t - 2*Real.log a)/(r-2) :=
      (le_div_iff₀ rankPos).mpr (by nlinarith only [combined, constants])
    _ = _ := by
      field_simp [rankPos.ne']
      ring

/-- For the squarefree binary section, the two inequalities of `Claim.transverseDeterminant`
eliminate the height of the hyperplane. The constant is uniform in the rank
and is chosen before the equation and the three flag subspaces. -/
theorem noBinaryOutputs_of_transverseDeterminant
    (flag : Claim.transverseDeterminant) : Claim.noBinaryOutputs := by
  intro K _ _ n
  obtain ⟨C, bound⟩ := flag K n
  let c := max 1 C
  refine ⟨c^3, ?_⟩
  intro F A S H R form rank normal binary
  obtain ⟨determinant, discriminant⟩ := bound F A S H R form normal
  apply eliminateHyperplaneHeight (by exact_mod_cast rank) (le_max_left 1 C)
    (Height.mulHeight_pos _) (Height.mulHeight_pos _) (Height.mulHeight_pos _)
    (h := planeHeight H) (Height.mulHeight_pos _)
  · exact determinant.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg (Height.mulHeight_pos _).le _))
      (Height.mulHeight_pos _).le)
  · exact (discriminant binary).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg (Height.mulHeight_pos _).le _))
      (Height.mulHeight_pos _).le)

end DimensionGrowth
