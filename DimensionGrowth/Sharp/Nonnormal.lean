/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DoubleBox
public import DimensionGrowth.Sharp.SmallRank
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import Mathlib.Tactic

/-! Sharp dimension growth for nonnormal cubics in all dimensions. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open SharpDouble

theorem SharpDouble.shortBox (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4 ≤ n)
    (prev : estimate K n 1) (R : ℝ) (hr : 1 ≤ R) :
    ∃ C > (0:ℝ), ∀ F : Poly K (1+n), geoForm 3 F → singularCodim F 1 →
      ∀ B ≥ (1:ℝ), ¬shortFree F (R*B) → CardBound (zeroBox F B) (C*B^(1+n-2)) := by
  obtain ⟨C,hc,count⟩ := integralVertex K 1 n 1 hn prev R
  refine ⟨C,hc,?_⟩
  intro F geo sing B bo h
  unfold shortFree at h
  push Not at h
  obtain ⟨v,hv,nz⟩ := h
  have pos : 0 ≤ R*B := zero_le_one.trans (one_le_mul_of_one_le_of_one_le hr bo)
  obtain ⟨G,L,sur,eq,cap⟩ := vertexLineQuotient (kernelSpace F) (coeKernel F)
    ((coeKernel F).ge hv.1) nz pos hv.2
  exact count F G L geo sing sur eq B bo cap

theorem SharpDouble.next (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 3 ≤ m)
    (prev : estimate K (m+2) 1) : estimate K (m+3) 1 := by
  obtain ⟨A,hA,low⟩ := Result.sharpCubicSurfaceBase K (m+3) (by omega)
  obtain ⟨H,hH,large⟩ := sharpCoefficientInVariables Result.cubicGeneralCut K (m+3) (by omega)
  obtain ⟨R,hr,C,hc,long⟩ := longVertex K m hm
  obtain ⟨D,hd,short⟩ := shortBox K (m+2) (by omega) prev R hr
  rw [show 1+(m+2) = m+3 by omega] at short
  let idCoord := LinearEquiv.refl K (Vec K (m+3))
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  have mp := zero_lt_one.trans_le hM
  refine ⟨A+H+(C+D)*M^(m+1),by positivity,?_⟩
  intro F geo codim B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  by_cases few : effective F ≤ 4
  · exact (low F geo few B hb).weaken
      (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right hH.le)
        (le_add_of_nonneg_right (by positivity))) (by positivity))
  by_cases high : B^(81/100:ℝ) ≤ coeffHeight F
  · exact (large F geo B hb high).weaken
      (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left hA.le)
        (le_add_of_nonneg_right (by positivity))) (by positivity))
  have grow := le_mul_of_one_le_left bp.le hM
  have big := bo.trans grow
  have cut : coeffHeight F ≤ M*B := (le_of_not_ge high).trans
    ((Real.rpow_le_self_of_one_le bo (by norm_num)).trans grow)
  have raw : CardBound (zeroBox F (M*B)) ((C+D)*(M*B)^(m+1)) := by
    by_cases free : shortFree F (R*(M*B))
    · exact (long F geo codim (by omega) _ big cut free).weaken
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) (by positivity))
    · exact (short F geo codim _ big free).weaken
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) (by positivity))
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have pointCount := transfer F geo.1 B bo
  rw [idForm] at pointCount
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr pointCount).trans (raw.2.trans ?_)⟩
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

def Claim.cubicNonnormalSmall : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 4 ≤ n → estimate K n 1

theorem Result.cubicNonnormalSmall : Claim.cubicNonnormalSmall := by
  intro K _ _ n hn
  by_cases four : n = 4
  · subst n
    obtain ⟨E,he,two⟩ := cubicSurfaceHypersurface_count K
    exact ⟨E,he,fun F geo _ ↦ two F geo.1 geo.irreducible⟩
  obtain ⟨a,rfl⟩ : ∃ a, n=a+5 := ⟨n-5,by omega⟩
  clear hn four
  induction a with
  | zero =>
    obtain ⟨C,hc,three⟩ := Result.cubicThreefold K
    exact ⟨C,hc,fun F geo _ ↦ three F geo⟩
  | succ a ih => exact SharpDouble.next K (a+3) (by omega) ih

end DimensionGrowth
