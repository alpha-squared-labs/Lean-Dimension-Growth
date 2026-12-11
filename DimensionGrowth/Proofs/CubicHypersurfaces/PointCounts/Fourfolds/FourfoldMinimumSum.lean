/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionWidths

/-! The sum over four frame widths for the good cubic fourfold sections. The local
exponent 16/9 is the endpoint allowed by the global B⁴ budget. -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem fourfold_sectionHeight_budget {A B D ε : ℝ} (hA : 1 ≤ A) (hb : 2 ≤ B) (hD : 1 ≤ D)
    (hε : 0 < ε) (cap : D^5 ≤ A*B^2) :
    D^(((5:ℝ)+(1-16/9/4))+5*(ε/2)) * B^(16/9:ℝ) ≤ A^(10/9+ε/2)*B^(4+ε) := by
  have base : D^5 ≤ A*B^(2:ℝ) := by rwa [Real.rpow_two]
  have h := shortSection_height_power (β := 16/9) (zero_le_one.trans hD) (zero_le_one.trans hA)
    (by linarith : 0 < B) (by linarith : 0 ≤ 10/9+ε/2) base
  rw [show (2:ℝ)*(10/9+ε/2)+16/9 = 4+ε by ring] at h
  rw [show ((5:ℝ)+(1-16/9/4))+5*(ε/2) = 5*(10/9+ε/2) by ring]
  exact h

/-- In a frame box of widths L₁,…,L₄ there are O((∏ Lᵢ)⁵ L₁⁴)
distinct three-spaces provided the first width is the smallest. -/
theorem fourfoldSection_width_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ (S : Set (Submodule K (Vec K 6))) (L : Fin 4 → ℝ), 1 ≤ L 0 →
      (∀ i, L 0 ≤ L i) → (∀ U ∈ S, finrank K U = 4 ∧ ∀ i, 2*relMinimum U (i.val+1) ≤ L i) →
      CardBound S (C*(∏ i, L i)^5*L 0^4) := shortSection_width_count K 5

/-- A local point count of order (B/μ₁)^(16/9) in short sections
suffices for a global bound B^(4+ε), for every fixed number field. -/
theorem fourfoldSection_minimum_sum (K : Type) [Field K] [NumberField K] (A c ε : ℝ)
    (hA : 1 ≤ A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B D : ℝ), 2 ≤ B → 1 ≤ D → D^5 ≤ A*B^2 →
      ∀ (S : Set (Submodule K (Vec K 6))), (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ D) →
      ∀ T : S → Set (Point K 6), (∀ U, CardBound (T U) (c*(B/relMinimum U.val 1)^(16/9:ℝ))) →
        CardBound (⋃ U, T U) (C*B^(4+ε)) := by
  obtain ⟨C, hC, count⟩ := shortSection_minimum_sum K 5 (16/9) c (5*(ε/2))
    (by norm_num) (by norm_num) hc (by positivity)
  refine ⟨C*A^(10/9+ε/2), by positivity, ?_⟩
  intro B D hb hD cap S small T points
  exact (count B D hb hD S small T points).weaken
    ((mul_le_mul_of_nonneg_left (fourfold_sectionHeight_budget hA hb hD hε cap) hC.le).trans_eq (by ring))

end DimensionGrowth
