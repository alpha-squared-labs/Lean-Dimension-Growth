/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FullMoment
public import DimensionGrowth.Sharp.QuarticSurfaceGain
import Mathlib.Tactic

/-! Three simultaneous caps on lines, planes and three-spaces.
Only the hyperplane case of the moment estimate is needed. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpCaps

def budget (p q s t B L P J : ℝ) := model p q s B L P + J*B^t

def three (K : Type) [Field K] [NumberField K] (r : ℕ) (p q s t : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ F : Poly K r, geoForm 4 F → ∀ B L P J : ℝ, 2 ≤ B → 0 < L → 0 < P → 0 < J →
    ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 L → cap F S 3 P → cap F S 4 J →
      CardBound S (C*budget p q s t B L P J)

theorem sumThree
    (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 1 ≤ r)
    (p q s t a b d e E : ℝ) (he : 1 ≤ E)
    (mp : momentAt K r p 0) (mq : momentAt K r q 0) (ms : momentAt K r s 0) (mt : momentAt K r t 0)
    (pa : nextExponent 0 r p ≤ a) (qb : nextExponent 0 r q ≤ b)
    (sd : nextExponent 0 r s ≤ d) (te : nextExponent 0 r t ≤ e)
    (prev : three K r p q s t) :
    ∃ C > (0:ℝ), ∀ F : Poly K (r+1), geoForm 4 F → ∀ B L P J : ℝ, 2 ≤ B → 0 < L → 0 < P → 0 < J →
      ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 L → cap F S 3 P → cap F S 4 J →
      CardBound {x ∈ S | ∃ U : Submodule K (Vec K (r+1)), finrank K U = r ∧
        planeHeight U ≤ E*B^(1/(r:ℝ)) ∧ ¬SharpPencil.bad F 4 U ∧ x ∈ linearPoints U}
          (C*budget a b d e B L P J) := by
  obtain ⟨c,hc,heights⟩ := scaleHeight K r hr E he
  obtain ⟨A,hA,first⟩ := weightSum K r hr p c E 0 mp hc he
  obtain ⟨D,hD,second⟩ := weightSum K r hr q c E 0 mq hc he
  obtain ⟨G,hG,third⟩ := weightSum K r hr s c E 0 ms hc he
  obtain ⟨V,hV,fourth⟩ := weightSum K r hr t c E 0 mt hc he
  obtain ⟨_,_,all⟩ := Result.sharpFrameCount K (r+1) r
  obtain ⟨M,hm,lower⟩ := prev
  refine ⟨M*(A+D+G+V),by positivity,?_⟩
  intro F geo B L P J hb hl hP hJ S inc cl cp cj
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := E*B^(1/(r:ℝ))
  have high : 1 ≤ R := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo (by positivity))
  let X := {U : Submodule K (Vec K (r+1)) | finrank K U = r ∧ planeHeight U ≤ R ∧ ¬SharpPencil.bad F 4 U}
  have fin : X.Finite := (all R high).1.subset (fun _ h ↦ ⟨h.1,h.2.1⟩)
  let T := fin.toFinset
  let H (U : Submodule K (Vec K (r+1))) := c*B/relMinimum U 1
  let pts (U) := S ∩ linearPoints U
  have each (U) (hu : U ∈ T) : CardBound (pts U) (M*budget p q s t (H U) L P J) := by
    obtain ⟨dim,size,good⟩ := fin.mem_toFinset.mp hu
    obtain ⟨large,w,ht⟩ := heights B bo U dim size
    exact frameTransferThree bp hc F geo S inc cl cp cj U dim hr good w ht
      (fun Y hY ↦ lower Y hY (H U) L P J large hl hP hJ)
  have cover := sumCover T pts (fun U ↦ M*budget p q s t (H U) L P J) each
  refine (cover.subset ?_).weaken ?_
  · rintro x ⟨mem,U,dim,small,good,hit⟩
    exact ⟨U,fin.mem_toFinset.mpr ⟨dim,small,good⟩,mem,hit⟩
  have ok (U) (hu : U ∈ T) : finrank K U = r ∧ planeHeight U ≤ E*B^(1/(r:ℝ)) :=
    ⟨(fin.mem_toFinset.mp hu).1,(fin.mem_toFinset.mp hu).2.1⟩
  have t1 : ∑ U ∈ T, (H U)^p ≤ (A+D+G+V)*B^a := (first B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo pa) (by positivity) (by positivity))
  have t2 : ∑ U ∈ T, (H U)^q ≤ (A+D+G+V)*B^b := (second B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo qb) (by positivity) (by positivity))
  have t3 : ∑ U ∈ T, (H U)^s ≤ (A+D+G+V)*B^d := (third B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo sd) (by positivity) (by positivity))
  have t4 : ∑ U ∈ T, (H U)^t ≤ (A+D+G+V)*B^e := (fourth B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo te) (by positivity) (by positivity))
  simp only [budget,model,←Finset.mul_sum,Finset.sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add t1 (mul_le_mul_of_nonneg_left t2 hl.le))
    (mul_le_mul_of_nonneg_left t3 hP.le)) (mul_le_mul_of_nonneg_left t4 hJ.le)) hm.le).trans_eq
  ring

end DimensionGrowth.SharpCaps
