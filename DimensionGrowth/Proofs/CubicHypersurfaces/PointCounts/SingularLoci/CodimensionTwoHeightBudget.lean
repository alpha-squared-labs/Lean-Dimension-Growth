/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoFactorHeight
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels

/-! Eliminating the heights of the normal hyperplane and the span in
the count in singular codimension two. At rank three the full binary determinant supplies one more
inequality, together with the lower bound for a short-free vertex. -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem codimTwo_heightBudget {a h s e t c B : ℝ} {R : ℕ}
    (ha : 1≤a) (hh : 0<h) (hs : 1≤s) (he : 0<e) (ht : 1≤t) (hc : 1≤c) (hb : 1≤B)
    (rank : 3≤R) (low : t≤B^(19/25:ℝ))
    (transverse : a*h^((R:ℝ)/2)≤c*t^((R:ℝ)/2)*s)
    (factor : (e=s ∧ s^3≤c*t*h^3) ∨ e*s≤c*t*h^2)
    (three : R=3 → ∃ v>0, s^3*v≤c*t^3*a ∧ B^2≤c*v) :
    e≤c^4*B^(7/3:ℝ) := by
  have ap := zero_lt_one.trans_le ha
  have sp := zero_lt_one.trans_le hs
  have tp := zero_lt_one.trans_le ht
  have cp := zero_lt_one.trans_le hc
  have bp := zero_lt_one.trans_le hb
  have lc := Real.log_nonneg hc
  have la := Real.log_nonneg ha
  have ls := Real.log_nonneg hs
  have lt := Real.log_nonneg ht
  have lb := Real.log_nonneg hb
  have cap := Real.log_le_log tp low
  rw [Real.log_rpow bp] at cap
  have det := Real.log_le_log (mul_pos ap (Real.rpow_pos_of_pos hh _)) transverse
  rw [Real.log_mul ap.ne' (Real.rpow_pos_of_pos hh _).ne',Real.log_rpow hh,
    Real.log_mul (mul_pos cp (Real.rpow_pos_of_pos tp _)).ne' sp.ne',
    Real.log_mul cp.ne' (Real.rpow_pos_of_pos tp _).ne',Real.log_rpow tp] at det
  have faces : (Real.log e=Real.log s ∧ 3*Real.log s≤Real.log c+Real.log t+3*Real.log h) ∨
      Real.log e+Real.log s≤Real.log c+Real.log t+2*Real.log h := by
    rcases factor with ⟨eq,cut⟩ | cut
    · have w := Real.log_le_log (pow_pos sp 3) cut
      rw [Real.log_pow,Real.log_mul (mul_pos cp tp).ne' (pow_pos hh _).ne',Real.log_mul cp.ne' tp.ne',
        Real.log_pow] at w
      exact Or.inl ⟨congrArg Real.log eq,by simpa using w⟩
    · have w := Real.log_le_log (mul_pos he sp) cut
      rw [Real.log_mul he.ne' sp.ne',Real.log_mul (mul_pos cp tp).ne' (pow_pos hh _).ne',
        Real.log_mul cp.ne' tp.ne',Real.log_pow] at w
      exact Or.inr (by simpa using w)
  apply (Real.log_le_log_iff he (mul_pos (pow_pos cp _) (Real.rpow_pos_of_pos bp _))).mp
  rw [Real.log_mul (pow_pos cp _).ne' (Real.rpow_pos_of_pos bp _).ne',Real.log_pow,Real.log_rpow bp]
  by_cases r3 : R=3
  · obtain ⟨v,vp,binary,long⟩ := three r3
    have w := Real.log_le_log (mul_pos (pow_pos sp 3) vp) binary
    have vbound := Real.log_le_log (pow_pos bp 2) long
    rw [Real.log_mul (pow_pos sp _).ne' vp.ne',Real.log_pow,
      Real.log_mul (mul_pos cp (pow_pos tp _)).ne' ap.ne',
      Real.log_mul cp.ne' (pow_pos tp _).ne',Real.log_pow] at w
    rw [Real.log_pow,Real.log_mul cp.ne' vp.ne'] at vbound
    rw [r3] at det
    norm_num at det w vbound ⊢
    rcases faces with ⟨eq,cut⟩ | cut <;> linarith
  · have r4 : (4:ℝ)≤R := by exact_mod_cast (show 4≤R by omega)
    have two : 2*(Real.log h-Real.log t) ≤ Real.log c+Real.log s := by
      rcases le_total (Real.log h) (Real.log t) with hl | hl
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr r4) (sub_nonneg.mpr hl)]
    rcases faces with ⟨eq,cut⟩ | cut <;> norm_num <;> linarith

end DimensionGrowth
