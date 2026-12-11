/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionWidths
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount

/-! Lines in short projective three-spaces. Both estimates use the original
Plücker height and are uniform over the line and section families. -/

public noncomputable section
open Module
namespace DimensionGrowth

private theorem sectionLine_window (m : ℕ) {R : ℝ} (pos : 0 < R) (η B : ℝ) :
    R^(((m+1:ℕ):ℝ)+η) * (1+B^2/R) = R^((m:ℝ)+η)*(R+B^2) := by
  rw [show ((m+1:ℕ):ℝ)+η = ((m:ℝ)+η)+1 by push_cast; ring, Real.rpow_add pos ((m:ℝ)+η), Real.rpow_one]
  field_simp

/-- In Pᵐ, sum over all lines of Plücker height at most D, paying the
factor 1/R in the point bound at the actual dyadic height R. -/
theorem shortAmbientLinePoints (lineEstimate : Claim.lineCount) (K : Type) [Field K] [NumberField K]
    (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 2 ≤ B → 1 ≤ D →
      CardBound (atHeight {q : Point K (m+1) | ∃ W : Submodule K (Vec K (m+1)),
        finrank K W = 2 ∧ planeHeight W ≤ D ∧ q ∈ linearPoints W} B) (C*(D^((m:ℝ)+η)*(D+B^2))) := by
  classical
  let θ := η/2
  have hθ : 0 < θ := half_pos hη
  obtain ⟨c, hc, lines⟩ := lineEstimate K (m+1)
  obtain ⟨a, ha, num⟩ := ambientSubspaces_height_count K (m+1) 2 (by decide) θ hθ
  let l := 1/(θ*Real.log 2)+1
  let M := a*2^(((m+1:ℕ):ℝ)+θ)*c
  have pl : 0 < l := by dsimp [l]; positivity
  have pm : 0 < M := by dsimp [M]; positivity
  refine ⟨l*M, mul_pos pl pm, ?_⟩
  intro B D hb hD
  have pd := zero_lt_one.trans_le hD
  obtain ⟨b, low, high⟩ := exists_nat_pow_near hD (by norm_num : (1:ℝ) < 2)
  let R (i : Fin (b+1)) := (2:ℝ)^i.val
  let bin (i : Fin (b+1)) := {W : Submodule K (Vec K (m+1)) | finrank K W = 2 ∧
    R i ≤ planeHeight W ∧ planeHeight W ≤ 2*R i}
  let pts (i : Fin (b+1)) := atHeight {q : Point K (m+1) | ∃ W ∈ bin i, q ∈ linearPoints W} B
  have each (i) : CardBound (pts i) (M*(D^((m:ℝ)+θ)*(D+B^2))) := by
    have unit : 1 ≤ R i := one_le_pow₀ (by norm_num)
    have pr := zero_lt_one.trans_le unit
    have small : R i ≤ D := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ i.isLt)).trans low
    have indices := (num (2*R i) (by linarith)).subset (show bin i ⊆ _ from fun _ h ↦ ⟨h.1,h.2.2⟩)
    let parts (W : bin i) := atHeight (linearPoints W.val) B
    have per (W : bin i) : CardBound (parts W) (c*(1+B^2/R i)) := (lines _ W.property.1 B hb).weaken
      (mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg B) pr W.property.2.1) _) hc.le)
    refine (cardBound_of_set_cover indices (pts i) parts ?_ (by positivity) per).weaken ?_
    · rintro q ⟨⟨W, hw, inside⟩, height⟩
      exact ⟨⟨W, hw⟩, inside, height⟩
    · rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) pr.le]
      calc
        _ = M*(R i^(((m+1:ℕ):ℝ)+θ)*(1+B^2/R i)) := by dsimp [M]; ring
        _ ≤ _ := by rw [sectionLine_window m pr]; gcongr
  refine (cardBound_of_finite_cover _ pts ?_ each).weaken ?_
  · rintro q ⟨⟨W, rank, small, inside⟩, height⟩
    have unit : 1 ≤ planeHeight W := Height.one_le_mulHeight _
    obtain ⟨j, lo, hi⟩ := exists_nat_pow_near unit (by norm_num : (1:ℝ) < 2)
    have jm : j < b+1 := by
      by_contra! ge
      exact high.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ge).trans (lo.trans small))
    exact ⟨⟨j,jm⟩, ⟨W, ⟨rank, lo, by simpa only [R, pow_succ'] using hi.le⟩, inside⟩, height⟩
  · rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (l*D^θ)*(M*(D^((m:ℝ)+θ)*(D+B^2))) := mul_le_mul_of_nonneg_right
        (dyadicLevels_bound hD hθ low) (by positivity)
      _ = _ := by
        rw [show (m:ℝ)+η = ((m:ℝ)+θ)+θ by dsimp [θ]; ring, Real.rpow_add pd ((m:ℝ)+θ) θ]; ring

/-- Above D, charge a line to each short section which assigned it.
Only a uniform bound H for the number of lines on each section is needed. -/
theorem longSectionLinePoints (lineEstimate : Claim.lineCount) (K : Type) [Field K] [NumberField K]
    (m : ℕ) (H η : ℝ) (hH : 0 < H) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 2 ≤ B → 1 ≤ D →
      ∀ (S : Set (Submodule K (Vec K (m+1)))), (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ D) →
      ∀ (lines : S → Set (Submodule K (Vec K (m+1)))), (∀ U, CardBound (lines U) H) →
        (∀ U, ∀ W ∈ lines U, finrank K W = 2) →
      CardBound (atHeight {q : Point K (m+1) | ∃ U : S, ∃ W ∈ lines U,
        D < planeHeight W ∧ q ∈ linearPoints W} B) (C*(D^((m:ℝ)+η)*(D+B^2))) := by
  classical
  obtain ⟨a, ha, count⟩ := ambientSubspaces_height_count K (m+1) 4 (by decide) η hη
  obtain ⟨c, hc, line⟩ := lineEstimate K (m+1)
  refine ⟨a*H*c, by positivity, ?_⟩
  intro B D hb hD S small lines num rank
  let part (U : S) := atHeight {q : Point K (m+1) | ∃ W ∈ lines U, D < planeHeight W ∧ q ∈ linearPoints W} B
  have per (U) : CardBound (part U) (H*(c*(1+B^2/D))) := by
    let long := {W ∈ lines U | D < planeHeight W}
    refine cardBound_of_set_cover ((num U).subset (show long ⊆ lines U from fun _ h ↦ h.1)) (part U)
      (fun W ↦ atHeight (linearPoints W.val) B) ?_ (by positivity) ?_
    · rintro q ⟨⟨W, hw, big, inside⟩, height⟩
      exact ⟨⟨W,hw,big⟩, inside, height⟩
    · intro W
      exact (line _ (rank U _ W.property.1) B hb).weaken (mul_le_mul_of_nonneg_left
        (add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg B) (zero_lt_one.trans_le hD) W.property.2.le) _) hc.le)
  refine (cardBound_of_set_cover ((count D hD).subset small) _ part ?_ (by positivity) per).weaken ?_
  · rintro q ⟨⟨U, W, hw, big, inside⟩, height⟩
    exact ⟨U, ⟨W,hw,big,inside⟩,height⟩
  · rw [← sectionLine_window m (zero_lt_one.trans_le hD) η B]
    exact le_of_eq (by ring)

/-- Converting the common long- and short-line bound to the point
height when Dᵐ ≤ ABᵇ and D ≤ AB². -/
theorem sectionLines_at_cutoff {m : ℕ} {D A B b t : ℝ} (hD : 1 ≤ D) (hA : 1 ≤ A) (hB : 0 < B)
    (ht : 0 ≤ t) (cap : D^m ≤ A*B^b) (small : D ≤ A*B^2) :
    D^((m:ℝ)+(m:ℝ)*t)*(D+B^2) ≤ ((A+1)*A^(1+t))*B^(b*(1+t)+2) := by
  have hd := zero_le_one.trans hD
  have p : 0 ≤ 1+t := by linarith
  have pow := shortSection_height_power (β := 2) hd (zero_le_one.trans hA) hB p cap
  rw [show (m:ℝ)*(1+t) = (m:ℝ)+(m:ℝ)*t by ring, Real.rpow_two] at pow
  calc
    _ ≤ D^((m:ℝ)+(m:ℝ)*t)*((A+1)*B^2) := by rw [add_mul, one_mul]; gcongr
    _ = (A+1)*(D^((m:ℝ)+(m:ℝ)*t)*B^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left pow (by linarith : 0 ≤ A+1)).trans_eq (by ring)

end DimensionGrowth
