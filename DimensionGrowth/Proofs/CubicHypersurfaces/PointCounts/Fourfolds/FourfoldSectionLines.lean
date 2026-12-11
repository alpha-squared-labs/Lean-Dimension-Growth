/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionLines

/-! The contribution from lines on the good cubic surface sections. Short lines are summed in
the original projective space. A long line is charged to its section. -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem fourfold_lineHeight_budget {A B D ε : ℝ} (hA : 1 ≤ A) (hb : 2 ≤ B) (hD : 1 ≤ D)
    (hε : 0 < ε) (cap : D^5 ≤ A*B^2) :
    D^((5:ℝ)+5*(ε/2))*(D+B^2) ≤ ((A+1)*A^(1+ε/2))*B^(4+ε) := by
  have base : D^5 ≤ A*B^(2:ℝ) := by rwa [Real.rpow_two]
  have h := sectionLines_at_cutoff hD hA (by linarith : 0 < B) (half_pos hε).le base
    ((le_self_pow₀ hD (by decide : 5 ≠ 0)).trans cap)
  rwa [show (2:ℝ)*(1+ε/2)+2 = 4+ε by ring] at h

/-- All the points on all rational lines in P⁵ of Plücker height at
most D, irrespective of the cubic. The exponent uses the weight 1/R in
the line bound before summing over heights R ≤ D. -/
theorem fourfold_shortLinePoints (K : Type) [Field K] [NumberField K] (A ε : ℝ)
    (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B D : ℝ, 2 ≤ B → 1 ≤ D → D^5 ≤ A*B^2 →
      CardBound (atHeight {q : Point K 6 | ∃ W : Submodule K (Vec K 6),
        finrank K W = 2 ∧ planeHeight W ≤ D ∧ q ∈ linearPoints W} B) (C*B^(4+ε)) := by
  obtain ⟨C, hC, short⟩ := shortAmbientLinePoints lineCount K 5 (5*(ε/2)) (by positivity)
  refine ⟨C*((A+1)*A^(1+ε/2)), by positivity, ?_⟩
  intro B D hb hD cap
  exact (short B D hb hD).weaken
    ((mul_le_mul_of_nonneg_left (fourfold_lineHeight_budget hA hb hD hε cap) hC.le).trans_eq (by ring))

/-- A family of short three-spaces, with at most H rational lines
assigned to each one. This counts only the assigned lines of height
above D and allows coincidences between the different sections. -/
theorem fourfold_longLinePoints (K : Type) [Field K] [NumberField K] (A H ε : ℝ)
    (hA : 1 ≤ A) (hH : 0 < H) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B D : ℝ), 2 ≤ B → 1 ≤ D → D^5 ≤ A*B^2 →
      ∀ (S : Set (Submodule K (Vec K 6))), (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ D) →
      ∀ (lines : S → Set (Submodule K (Vec K 6))), (∀ U, CardBound (lines U) H) →
        (∀ U, ∀ W ∈ lines U, finrank K W = 2) →
      CardBound (atHeight {q : Point K 6 | ∃ U : S, ∃ W ∈ lines U,
        D < planeHeight W ∧ q ∈ linearPoints W} B) (C*B^(4+ε)) := by
  obtain ⟨C, hC, long⟩ := longSectionLinePoints lineCount K 5 H (5*(ε/2)) hH (by positivity)
  refine ⟨C*((A+1)*A^(1+ε/2)), by positivity, ?_⟩
  intro B D hb hD cap S small lines num rank
  exact (long B D hb hD S small lines num rank).weaken
    ((mul_le_mul_of_nonneg_left (fourfold_lineHeight_budget hA hb hD hε cap) hC.le).trans_eq (by ring))

end DimensionGrowth
