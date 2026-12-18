/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticMoment
import Mathlib.Tactic

/-! The quartic moment on all rank-four subspaces, before choosing which
geometrically integral slices to use. The estimate is uniform in all four
heights, including the height of the original equation. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth

def Claim.quarticNegativeMoment : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A α η : ℝ), 1 ≤ A → 0 < α → α ≤ 1/8 → 0 < η →
    ∃ C > (0:ℝ), ∃ R ≥ (2:ℝ), ∀ (F : Poly K (n+1)) (B D J : ℝ),
      F.IsHomogeneous 4 → F ≠ 0 → 1 ≤ B → coeffHeight F ≤ B^A → 1 ≤ J → 1 ≤ D → D ≤ A*B →
      (sectionWindow K (n+1) D J).Finite ∧
      (∑ᶠ U ∈ sectionWindow K (n+1) D J, (fibreHeight F U R)^(-α)) ≤
        C*B^η*D^n*J^(4-4*α)

theorem Result.quarticNegativeMoment : Claim.quarticNegativeMoment := by
  intro K _ _ n A α η hA hα hi hη
  obtain ⟨C,R,hr,count⟩ := sectionQuartic_minimumMoment K n hA hα (by linarith) hη
  let M := max 1 C
  have mp : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨3*M,by positivity,R,hr,?_⟩
  intro F B D J hom nf hb low hj hd cap
  obtain ⟨fin,estimate⟩ := count F B D J hom nf hb low hj hd cap
  have bp := zero_lt_one.trans_le hb
  have dp := zero_lt_one.trans_le hd
  have jp := zero_lt_one.trans_le hj
  have gain : (coeffHeight F*J^4)^(-α) ≤ J^(-(4*α)) := calc
    _ ≤ (J^4)^(-α) := Real.rpow_le_rpow_of_nonpos (by positivity)
      (le_mul_of_one_le_left (by positivity) (Height.one_le_mulHeight _)) (by linarith)
    _ = _ := by rw [← Real.rpow_natCast_mul jp.le]; norm_num
  have deep : J^(-9/16:ℝ) ≤ J^(-(4*α)) := Real.rpow_le_rpow_of_exponent_le hj (by linarith)
  have zero : J⁻¹ ≤ J^(-(4*α)) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hj (by linarith)
  refine ⟨fin,estimate.trans ?_⟩
  calc
    _ ≤ M*B^η*D^n*J^4*(3*J^(-(4*α))) := by
      apply mul_le_mul _ (by linarith only [gain,deep,zero]) _ (by positivity)
      · gcongr; exact le_max_right ..
      · unfold coeffHeight; positivity
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add jp,Real.rpow_ofNat]; ring

end DimensionGrowth
