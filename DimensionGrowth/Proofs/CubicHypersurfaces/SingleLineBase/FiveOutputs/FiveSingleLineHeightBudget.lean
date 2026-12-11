/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFrameFlag
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight

/-! Combining the nine-row minor and the polar square cancels the
three-normal height. A long original vertex then pays for the other
factor in the bound for the height of the four-normal kernel. -/
public noncomputable section
namespace DimensionGrowth.FiveSingleLine

/-- All heights are relative to the same number field. The height of
the polar hyperplane is retained with its full multiplicity. -/
theorem kernel_vertex_budget {a b f s r t u v : ℝ}
    (ha : 0≤a) (hf : 0<f) (hs : 0<s) (hv : 0<v)
    (square : u*s^2≤a*f*r^2) (minor : t^2*r^2*v≤b*s*f^5) :
    u*t^2*s*v≤(a*b)*f^6 := by
  apply (mul_le_mul_iff_left₀ hs).mp
  calc
    (u*t^2*s*v)*s = (t^2*v)*(u*s^2) := by ring
    _ ≤ (t^2*v)*(a*f*r^2) := mul_le_mul_of_nonneg_left square (mul_nonneg (sq_nonneg _) hv.le)
    _ = (a*f)*(t^2*r^2*v) := by ring
    _ ≤ (a*f)*(b*s*f^5) := mul_le_mul_of_nonneg_left minor (mul_nonneg ha hf.le)
    _ = ((a*b)*f^6)*s := by ring

/-- In the original short-free box the entire interval up to
B^((n-8)/4) satisfies the four-normal kernel counting threshold. -/
theorem kernel_height_of_lowCoefficient {n : ℕ} (hn : 10≤n) {B c f s t u v : ℝ}
    (big : 1≤B) (hc : 1≤c) (hf : 0<f) (hs : 0<s) (ht : 1≤t) (hu : 1≤u)
    (hv : 0<v) (vertex : B^(n-9)≤c*v) (budget : u*t^2*s*v≤c*f^6)
    (low : f≤B^(((n:ℝ)-8)/4)) : s≤c^2*B^(((n:ℝ)-6)/2) := by
  have bp := zero_lt_one.trans_le big
  have cp := zero_lt_one.trans_le hc
  have cost : s*v≤c*f^6 := by
    have one := one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ ht (n:=2))
    calc
      _ ≤ (u*t^2)*(s*v) := le_mul_of_one_le_left (mul_pos hs hv).le one
      _ = _ := by ring
      _ ≤ _ := budget
  have low' := pow_le_pow_left₀ hf.le low 6
  rw [←Real.rpow_mul_natCast bp.le] at low'
  have hn' : (9:ℕ)≤n := by omega
  have exponent : ((n:ℝ)-8)/4*6 = ((n:ℝ)-6)/2+(n-9:ℕ) := by rw [Nat.cast_sub hn'];push_cast;ring
  rw [show ((6:ℕ):ℝ)=6 from rfl,exponent,Real.rpow_add bp,Real.rpow_natCast] at low'
  apply (mul_le_mul_iff_left₀ (pow_pos bp (n-9))).mp
  calc
    s*B^(n-9) ≤ s*(c*v) := mul_le_mul_of_nonneg_left vertex hs.le
    _ = c*(s*v) := by ring
    _ ≤ c*(c*f^6) := mul_le_mul_of_nonneg_left cost cp.le
    _ ≤ c*(c*(B^(((n:ℝ)-6)/2)*B^(n-9))) := by gcongr
    _ = _ := by ring

end DimensionGrowth.FiveSingleLine
