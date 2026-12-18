/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CubicAllThree
public import DimensionGrowth.Sharp.CubicCodimFour
public import DimensionGrowth.Sharp.CubicCodimTwo
public import DimensionGrowth.Sharp.CubicPolarFive
public import DimensionGrowth.Sharp.Transfer
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import Mathlib.Tactic

/-! Uniform cubic estimates at the exact exponent. The codimension-four
branch only uses the preceding hypersurface dimension. -/
@[expose] public noncomputable section
namespace DimensionGrowth
open SharpHeavy

def Claim.cubicHighStep : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 8 ≤ d →
    sharpHypersurfaceAt K (d-1) 3 → sharpHypersurfaceAt K d 3

theorem Result.cubicHighStep : Claim.cubicHighStep := by
  intro K _ _ d hd prev
  have hn : 10 ≤ d+2 := by omega
  have one : sharp K (d+2) (fun F _ ↦ singularCodim F 1) := by
    obtain ⟨c,hc,count⟩ := cubicNonnormalSmall K (d+2) (by omega)
    exact toFamily (by omega) ⟨c,hc,fun F geo B hb sing ↦ count F geo sing B hb⟩
  have four := cubicCodimFour K (d+2) hn (by rw [show d+2-3=d-1 by omega]; exact prev)
  obtain ⟨c,hc,count⟩ := join (join one (cubicCodimTwo K (d+2) (by omega)))
    (join (cubicAllThree K _ hn) (join four (cubicPolarFive K (d+2) (by omega))))
  refine ⟨c,hc,?_⟩
  intro F geo B hb
  obtain ⟨r,pos,div⟩ := cubic_singularCodim_exists geo
  rw [show B^d=B^(((d+2:ℕ):ℝ)-2+0) by rw [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right, add_zero, Real.rpow_natCast]]
  apply count F geo B hb
  rcases le_or_gt 5 r with large|small
  · exact Or.inr (Or.inr (Or.inr ⟨r,large,div⟩))
  interval_cases r
  · exact Or.inl (Or.inl div)
  · exact Or.inl (Or.inr div)
  · exact Or.inr (Or.inl div)
  · exact Or.inr (Or.inr (Or.inl div))

theorem sharpPlaneCurveAt (K : Type) [Field K] [NumberField K] (δ : ℕ) (hδ : 2 ≤ δ) :
    sharpHypersurfaceAt K 1 δ := by
  obtain ⟨c,pos,count⟩ := fixedDegreePlaneCurve_count K δ hδ
  refine ⟨c,pos,?_⟩
  intro F geo B two
  apply (count F geo B two).weaken
  have hd : (2:ℝ) ≤ δ := by exact_mod_cast hδ
  rw [pow_one]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B)
    ((div_le_one (by linarith : (0:ℝ)<δ)).mpr hd)).trans_eq (Real.rpow_one B)) pos.le

theorem Result.sharpCubicHypersurfaces : Claim.sharpCubicHypersurfaces := by
  intro K _ _ d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro pos
    by_cases large : 8 ≤ d
    · exact cubicHighStep K d large (ih (d-1) (by omega) (by omega))
    interval_cases d
    · exact sharpPlaneCurveAt K 3 (by decide)
    · obtain ⟨c,hc,count⟩ := cubicSurfaceHypersurface_count K
      exact ⟨c,hc,fun F geo ↦ count F geo.1 geo.irreducible⟩
    · exact cubicThreefold K
    · exact cubicFourfold K
    · exact cubicFivefold K
    · exact cubicSixfold K
    · exact cubicSevenfold K

theorem Result.sharpCubics : Claim.sharpCubics :=
  Step.sharpCubics sharpCubicHypersurfaces sharpProjection

end DimensionGrowth

