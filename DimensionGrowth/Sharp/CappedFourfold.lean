/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CappedStep
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeSurfaceCount
import Mathlib.Tactic

/-! Numerical choices for the two steps. The constants are independent of
the two caps, the set being counted and all coefficients. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpCaps SharpQuartic

def Claim.quarticCappedThreefold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], estimate K 5 (290/100) (219/100) (3/2)

def Claim.quarticCappedFourfold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], estimate K 6 4 (331/100) (265/100)

theorem Result.quarticCappedThreefold : Claim.quarticCappedThreefold := by
  intro K _ _
  refine SharpCaps.step K 2 (7/4) 1 0 (290/100) (219/100) (3/2) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num [liftedPower,nextExponent])
    (by norm_num [liftedPower,nextExponent]) (by norm_num [liftedPower,nextExponent]) (by norm_num)
    (fun δ hd _ ↦ fixedDegreeIntegralSurface_count K 4 δ hd _ (by norm_num)) (base K) ?_
  obtain ⟨a,ha,divs⟩ := Result.quarticCappedDivisors K 2
  obtain ⟨H,hH,count⟩ := Result.sharpLinearDivisors K 2 4 (by decide)
  refine ⟨a*(H+1),by positivity,?_⟩
  intro F geo B L P hb hl hp S sub _ cp
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨fin,size⟩ := count F geo B bo
  let T := fin.toFinset
  have inside : ↑T ⊆ linearDivisors F := fun _ h ↦ (fin.mem_toFinset.mp h).1
  have num : (T.card:ℝ) ≤ H*B^(1/2:ℝ) := by
    rw [←Set.ncard_eq_toFinset_card _ fin]
    convert size using 3
    norm_num
  refine ((divs F geo B P bo hp S sub cp T inside).subset ?_).weaken ?_
  · rintro x ⟨mem,no⟩
    change ¬∀ W : Submodule K (Vec K 5), finrank K W = 3 → (∀ y ∈ W, eval y F = 0) →
        planeHeight W ≤ B → x ∉ linearPoints W at no
    push Not at no
    obtain ⟨W,rk,van,small,hit⟩ := no
    exact ⟨mem,W,fin.mem_toFinset.mpr ⟨⟨rk,van⟩,small⟩,hit⟩
  · have main : (T.card:ℝ)*B^2 ≤ H*B^(290/100:ℝ) := by
      refine (mul_le_mul_of_nonneg_right num (by positivity : 0 ≤ B^2)).trans ?_
      rw [mul_assoc,←Real.rpow_two B,←Real.rpow_add bp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by norm_num)) hH.le
    rw [show ((↑(2:ℕ):ℝ)+1)/2 = 3/2 by norm_num,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha.le
    dsimp [model]
    apply (add_le_add main le_rfl).trans
    have l : 0 ≤ L*B^(219/100:ℝ) := by positivity
    have u : 0 ≤ B^(290/100:ℝ) := by positivity
    have v : 0 ≤ P*B^(3/2:ℝ) := by positivity
    nlinarith

theorem Result.quarticCappedFourfold : Claim.quarticCappedFourfold := by
  intro K _ _
  have est (δ : ℕ) (hd : 2 ≤ δ) (_ : δ ≤ 4) : varietyEstimate K 5 δ (· = 3) (1/10) := by
    by_cases h : δ = 3
    · subst δ
      exact cubicThreefolds_proved K 5 _ (by norm_num)
    obtain ⟨M,hm,all⟩ := noncubicDimensionGrowth K 5 δ hd h (1/10) (by norm_num)
    exact ⟨M,hm,fun I d pr deg _ ↦ all I d pr deg⟩
  refine SharpCaps.step K 3 (290/100) (219/100) (3/2) 4 (331/100) (265/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [liftedPower,nextExponent]) (by norm_num [liftedPower,nextExponent]) (by norm_num [liftedPower,nextExponent])
    (by norm_num) est (Result.quarticCappedThreefold K) ?_
  obtain ⟨A,ha,low⟩ := Result.quarticSmallDivisors K 3
  refine ⟨A,ha,?_⟩
  intro F geo B L P hb hl hp S sub _ _
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  refine ((low F geo B bo).subset ?_).weaken ?_
  · rintro x ⟨mem,no⟩
    change ¬∀ W : Submodule K (Vec K 6), finrank K W = 4 → (∀ y ∈ W, eval y F = 0) →
        planeHeight W ≤ B → x ∉ linearPoints W at no
    push Not at no
    obtain ⟨W,rk,van,small,hit⟩ := no
    exact ⟨⟨W,⟨rk,van⟩,small.trans (le_self_pow₀ bo (by decide)),hit⟩,(sub mem).2⟩
  · rw [model,Real.rpow_ofNat B 4]
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end DimensionGrowth
