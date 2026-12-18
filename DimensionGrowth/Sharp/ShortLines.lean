/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionWidths
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount

public import DimensionGrowth.Sharp.LineBudget
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionGoodPoints
import Mathlib.Tactic

/-! The two endpoint line sums, using the exact Grassmann count.
Adapted from ShortSectionLines and ProjectiveCubicCoefficients. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SharpSections

theorem shortLines (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 2 ≤ B → 1 ≤ D →
      CardBound (atHeight {p | ∃ U : Submodule K (Vec K (m+1)), finrank K U = 2 ∧
        planeHeight U ≤ D ∧ p ∈ linearPoints U} B) (C*(D^m*(D+B^2))) := by
  obtain ⟨a,ha,all⟩ := Result.sharpGrassmannBudget K (m+1) (by omega)
  refine ⟨a,ha,fun B D hb hd ↦ (all D hd B hb).weaken ?_⟩
  rw [Nat.add_sub_cancel,pow_succ]
  exact le_of_eq (by ring)

theorem longLines (K : Type) [Field K] [NumberField K]
    (m : ℕ) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 2 ≤ B → 1 ≤ D →
      ∀ (S : Set (Submodule K (Vec K (m+1)))), (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ D) →
      ∀ (lines : S → Set (Submodule K (Vec K (m+1)))), (∀ U, CardBound (lines U) H) →
        (∀ U, ∀ W ∈ lines U, finrank K W = 2) →
      CardBound (atHeight {q : Point K (m+1) | ∃ U : S, ∃ W ∈ lines U,
        D < planeHeight W ∧ q ∈ linearPoints W} B) (C*(D^m*(D+B^2))) := by
  classical
  obtain ⟨a, ha, count⟩ := Result.sharpFrameCount K (m+1) 4
  obtain ⟨c, hc, line⟩ := lineCount K (m+1)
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
  · have pd := zero_lt_one.trans_le hD
    rw [pow_succ]
    exact le_of_eq (by field_simp)

theorem boundedCoefficients (K : Type) [Field K] [NumberField K] (m : ℕ)
    {A : ℝ} (hA : 1 ≤ A)
    (S : Poly K (m+1) → ℝ → Set (Point K (m+1))) (subset : ∀ F R, S F R ⊆ hypersurface F)
    (bounded : ∀ A' : ℝ, 1 ≤ A' → ∃ c > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ B^A' → 1 ≤ R → R ≤ A'*B^((m+1-4:ℝ)/m) →
      CardBound (atHeight (S F R) B) (c*B^(m+1-2:ℝ))) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ), geoForm 3 F → 2 ≤ B → 1 ≤ R →
      R ≤ A*B^((m+1-4:ℝ)/m) → CardBound (atHeight (S F R) B) (C*B^(m+1-2:ℝ)) := by
  obtain ⟨E,c,_,hc,cases⟩ := projectiveCubic_coefficientCases K m
  let A' := max E A
  obtain ⟨g,_,low⟩ := bounded A' (hA.trans (le_max_right ..))
  refine ⟨max c g,hc.trans_le (le_max_left ..),?_⟩
  intro F B R hf hB hR bound
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  rcases cases F B hf hB with height | all
  · exact (low F B R hf hB (height.trans (Real.rpow_le_rpow_of_exponent_le unit (le_max_left ..)))
      hR (bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg pb.le _)))).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg pb.le _))
  · apply CardBound.weaken (b := max c g * B^(m+1-2:ℝ)) (a := c*B^((m+1-2):ℝ))
    · exact all.subset (fun _ hx ↦ ⟨subset F R hx.1,hx.2⟩)
    exact
      (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le unit (by linarith))
        (Real.rpow_nonneg pb.le _) (hc.trans_le (le_max_left ..)).le)

end DimensionGrowth.SharpSections
