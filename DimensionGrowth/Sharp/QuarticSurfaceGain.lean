/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticCurveWeights
import Mathlib.Tactic

/-! Add the actual line caps to the refined conic budget. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpCaps SharpQuartic

def Claim.quarticSurfaceGain : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], estimate K 4 (17/10) 1 0

theorem Result.quarticSurfaceGain : Claim.quarticSurfaceGain := by
  intro K _ _
  have slope : 3 ≤ (3/4:ℝ)*(2*((↑(4:ℕ):ℝ)^(1/2:ℝ))) := by
    rw [←Real.sqrt_eq_rpow]
    have h : (2:ℝ) ≤ Real.sqrt (↑(4:ℕ)) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  obtain ⟨M,hm,cover⟩ := SharpSurface.curveCover K 4 (by decide) (3/4) slope
  obtain ⟨A,ha,higher⟩ := SharpSurface.quarticHigher projectiveCurvePointBounds_proved K M hm
  obtain ⟨C,hc,conic⟩ := Result.quarticConicCost K
  obtain ⟨H,hh,low⟩ := Result.sharpSurfaceLines K 4 (by decide)
  obtain ⟨c,hc',lines⟩ := Result.quarticLineCost K
  let D := 4*M+C*(1+M)+A+c*(M+H)+c
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D,dp,?_⟩
  intro F geo B L P hb hl hp S sub cl _
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨Z,total⟩ := cover F geo B hb
  have size := Z.size_le_degreeSum.trans total
  let U (i : Fin Z.size) := Submodule.span K (Projectivization.rep '' idealPoints (Z.curve i))
  let active := Finset.univ.filter fun i ↦ U i∈surfaceLines F
  obtain ⟨fin,num⟩ := low F geo B hb
  let T := active.image U ∪ fin.toFinset
  have inside : ↑T ⊆ surfaceLines F := by
    intro W h
    rcases Finset.mem_union.mp h with mem|mem
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
      exact (Finset.mem_filter.mp hi).2
    · exact (fin.mem_toFinset.mp mem).1
  have tiny : (Z.size:ℝ) ≤ M*B^(17/10:ℝ) := size.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by norm_num)) hm.le)
  have card : (T.card:ℝ) ≤ (M+H)*B^(17/10:ℝ) := by
    rw [add_mul]
    apply (Nat.cast_le.mpr (Finset.card_union_le ..)).trans
    rw [Nat.cast_add,←Set.ncard_eq_toFinset_card _ fin]
    have upper : (active.image U).card ≤ Z.size :=
      (Finset.card_image_le.trans (Finset.card_le_univ active)).trans_eq (Fintype.card_fin _)
    exact add_le_add ((Nat.cast_le.mpr upper).trans tiny)
      (num.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by norm_num)) hh.le))
  let V (i : Fin Z.size) :=
    if finrank K (U i) ≤ 2 ∧ U i∉surfaceLines F then idealPoints (Z.curve i) else ∅
  have few (i) : CardBound (V i) (↑(4:ℕ):ℝ) := by
    unfold V
    split_ifs with h
    · exact (surfaceLine_properIntersection F geo.1 (by decide) _ h.1 h.2).subset
        (fun p hp ↦ ⟨hp _ (Z.containsForm i),Submodule.subset_span ⟨p,hp,rfl⟩⟩)
    · exact ⟨Set.finite_empty,by simp⟩
  have small := cardBound_of_finite_cover (⋃ i,V i) V (fun _ h ↦ Set.mem_iUnion.mp h) few
  have allPts := ((small.union (conic F geo B hb Z)).union (higher F B hb Z total)).union
    (lines F geo B L hb hl S sub cl T inside)
  refine (allPts.subset ?_).weaken ?_
  · intro x hx
    have h := sub hx
    obtain ⟨i,mem⟩ := Z.covers x h
    by_cases big : 3 ≤ Z.degree i
    · exact Or.inl (Or.inr ⟨⟨i,big,mem⟩,h.2⟩)
    by_cases hit : ∃ W ∈ T, x ∈ linearPoints W
    · exact Or.inr ⟨hx,hit⟩
    have no : U i ∉ surfaceLines F := fun hv ↦ hit ⟨_,Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hv⟩)),
      Submodule.subset_span ⟨x,mem,rfl⟩⟩
    by_cases few : finrank K (U i) ≤ 2
    · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,by simpa [V,few,no] using mem⟩)))
    have rank := curve_rationalSpan_rank _ (Z.prime i) (Z.dimDegree i)
    change finrank K (U i) ≤ _ at rank
    have d : Z.degree i = 2 := by omega
    refine Or.inl (Or.inl (Or.inr ⟨h,?_,i,d,show finrank K (U i) = 3 by omega,mem⟩))
    exact fun W rk van le onW ↦ hit ⟨W,Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨⟨rk,van⟩,le⟩),onW⟩
  · rw [Fintype.card_fin,Nat.cast_ofNat,mul_one,model,Real.rpow_one,Real.rpow_zero,mul_one]
    have middle : Z.size*B^(19/20:ℝ) ≤ M*B^(17/10:ℝ) := by
      refine (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ B^(19/20:ℝ))).trans_eq ?_
      rw [mul_assoc,←Real.rpow_add bp]; norm_num
    have extra : 0 ≤ D*P := by positivity
    have pos : c ≤ D := by unfold D; exact le_add_of_nonneg_left (by positivity)
    have h1 := mul_le_mul_of_nonneg_right pos (by positivity : 0 ≤ L*B)
    have h2 := mul_le_mul_of_nonneg_left middle hc.le
    have h3 := mul_le_mul_of_nonneg_left card hc'.le
    unfold D at *
    linarith only [h1,h2,h3,tiny,extra,show 0 ≤ c*B^(17/10:ℝ) by positivity]

end DimensionGrowth
