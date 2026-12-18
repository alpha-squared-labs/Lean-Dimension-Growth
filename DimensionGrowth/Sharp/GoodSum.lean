/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.WeightedHyperplanes
import Mathlib.Tactic

/-! Three terms suffice throughout the two hyperplane steps. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpCaps

def model (p q s B L P : ℝ) := B^p + L*B^q + P*B^s

theorem model_pos (p q s : ℝ) {B L P : ℝ} (hb : 0 < B) (hl : 0 < L) (hp : 0 < P) :
    0 < model p q s B L P := by dsimp [model]; positivity

def estimateWith (δ u : ℕ) (f g : ℝ → ℝ) (K : Type) [Field K] [NumberField K] (r : ℕ) (p q s : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ F : Poly K r, geoForm δ F → ∀ B L P : ℝ, 2 ≤ B → 0 < L → 0 < P →
    ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 (f L) → cap F S u (g P) →
      CardBound S (C*model p q s B L P)

abbrev estimate (K : Type) [Field K] [NumberField K] := estimateWith 4 3 id id K

theorem base (K : Type) [Field K] [NumberField K] : estimate K 4 (7/4) 1 0 := by
  obtain ⟨A,ha,bound⟩ := Result.quarticCappedSurface K
  refine ⟨A,ha,?_⟩
  intro F geo B L P hb hl hp S sub cl _
  refine (bound F geo B L hb hl S sub cl).weaken (mul_le_mul_of_nonneg_left ?_ ha.le)
  rw [model,Real.rpow_one,Real.rpow_zero,mul_one]
  linarith

theorem goodSumWith (δ u : ℕ) (f g : ℝ → ℝ) (η : ℝ)
    (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 1 ≤ r)
    (p q s a b d E : ℝ) (he : 1 ≤ E)
    (mp : momentAt K r p η) (mq : momentAt K r q η) (ms : momentAt K r s η)
    (pa : nextExponent η r p ≤ a) (qb : nextExponent η r q ≤ b) (sd : nextExponent η r s ≤ d)
    (prev : estimateWith δ u f g K r p q s) :
    ∃ C > (0:ℝ), ∀ F : Poly K (r+1), geoForm δ F → ∀ B L P : ℝ, 2 ≤ B → 0 < L → 0 < P →
      ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 (f L) → cap F S u (g P) →
      CardBound {x ∈ S | ∃ U : Submodule K (Vec K (r+1)), finrank K U = r ∧
        planeHeight U ≤ E*B^(1/(r:ℝ)) ∧ ¬SharpPencil.bad F δ U ∧ x ∈ linearPoints U}
          (C*model a b d B L P) := by
  obtain ⟨c,hc,heights⟩ := scaleHeight K r hr E he
  obtain ⟨A,hA,first⟩ := weightSum K r hr p c E η mp hc he
  obtain ⟨D,hD,second⟩ := weightSum K r hr q c E η mq hc he
  obtain ⟨G,hG,third⟩ := weightSum K r hr s c E η ms hc he
  obtain ⟨_,_,all⟩ := Result.sharpFrameCount K (r+1) r
  obtain ⟨M,hm,lower⟩ := prev
  refine ⟨M*(A+D+G),by positivity,?_⟩
  intro F geo B L P hb hl hP S inc cl cp
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := E*B^(1/(r:ℝ))
  have high : 1 ≤ R := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo (by positivity))
  let X := {U : Submodule K (Vec K (r+1)) | finrank K U = r ∧ planeHeight U ≤ R ∧ ¬SharpPencil.bad F δ U}
  have fin : X.Finite := (all R high).1.subset (fun _ h ↦ ⟨h.1,h.2.1⟩)
  let T := fin.toFinset
  let H (U : Submodule K (Vec K (r+1))) := c*B/relMinimum U 1
  let pts (U) := S ∩ linearPoints U
  have each (U) (hu : U ∈ T) : CardBound (pts U) (M*model p q s (H U) L P) := by
    obtain ⟨dim,size,good⟩ := fin.mem_toFinset.mp hu
    obtain ⟨large,w,ht⟩ := heights B bo U dim size
    exact frameTransfer bp hc F geo S inc cl cp U dim hr good w ht
      (fun Y hY ↦ lower Y hY (H U) L P large hl hP)
  have cover := sumCover T pts (fun U ↦ M*model p q s (H U) L P) each
  refine (cover.subset ?_).weaken ?_
  · rintro x ⟨mem,U,dim,small,good,hit⟩
    exact ⟨U,fin.mem_toFinset.mpr ⟨dim,small,good⟩,mem,hit⟩
  have ok (U) (hu : U ∈ T) : finrank K U = r ∧ planeHeight U ≤ E*B^(1/(r:ℝ)) :=
    ⟨(fin.mem_toFinset.mp hu).1,(fin.mem_toFinset.mp hu).2.1⟩
  have t1 : ∑ U ∈ T, (H U)^p ≤ (A+D+G)*B^a := (first B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo pa) (by positivity) (by positivity))
  have t2 : ∑ U ∈ T, (H U)^q ≤ (A+D+G)*B^b := (second B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo qb) (by positivity) (by positivity))
  have t3 : ∑ U ∈ T, (H U)^s ≤ (A+D+G)*B^d := (third B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo sd) (by positivity) (by positivity))
  simp only [model,←Finset.mul_sum,Finset.sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 (mul_le_mul_of_nonneg_left t2 hl.le))
    (mul_le_mul_of_nonneg_left t3 hP.le)) hm.le).trans_eq
  ring

theorem goodSum (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 1 ≤ r)
    (p q s a b d E : ℝ) (he : 1 ≤ E) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (pr : p ≤ (r:ℝ)) (qr : q ≤ (r:ℝ)) (sr : s ≤ (r:ℝ))
    (pa : liftedPower r p ≤ a) (qb : liftedPower r q ≤ b) (sd : liftedPower r s ≤ d)
    (prev : estimate K r p q s) :
    ∃ C > (0:ℝ), ∀ F : Poly K (r+1), geoForm 4 F → ∀ B L P : ℝ, 2 ≤ B → 0 < L → 0 < P →
      ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 L → cap F S 3 P →
      CardBound {x ∈ S | ∃ U : Submodule K (Vec K (r+1)), finrank K U = r ∧
        planeHeight U ≤ E*B^(1/(r:ℝ)) ∧ ¬SharpPencil.bad F 4 U ∧ x ∈ linearPoints U}
          (C*model a b d B L P) := by
  exact goodSumWith 4 3 id id (1/1000) K r hr p q s a b d E he
    (relaxedMoment K r hr p hp pr) (relaxedMoment K r hr q hq qr)
    (relaxedMoment K r hr s hs sr) pa qb sd prev

end DimensionGrowth.SharpCaps
