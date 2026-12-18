/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.EmbeddedHeights
public import DimensionGrowth.Sharp.HeightSums
import Mathlib.Tactic

/-! Use the height of the actual image, without a constant depending
on the embedding. The reciprocal estimates hold on every finite subset. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

def Claim.quarticDivisors : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ),
    ∃ H > (0:ℝ), ∀ (n : ℕ) (L : Vec K (d+3) →ₗ[K] Vec K n), Function.Injective L →
      ∀ F : Poly K (d+3), geoForm 4 F →
        (∀ R ≥ (1:ℝ), CardBound {U ∈ linearDivisors F | planeHeight (U.map L) ≤ R} (H*Real.sqrt R)) ∧
        (∀ D ≥ (1:ℝ), ∀ T : Finset (Submodule K (Vec K (d+3))),
          (∀ U ∈ T, U ∈ linearDivisors F ∧ D < planeHeight (U.map L)) →
          ∑ U ∈ T, (planeHeight (U.map L))⁻¹ ≤ 4*H/Real.sqrt D) ∧
        (∀ T : Finset (Submodule K (Vec K (d+3))), ↑T ⊆ linearDivisors F →
          ∑ U ∈ T, (planeHeight (U.map L))⁻¹ ≤ 5*H)

theorem Result.quarticDivisors : Claim.quarticDivisors := by
  intro K _ _ d
  obtain ⟨H,hH,base⟩ := embeddedDivisorCount K d 4 (by decide)
  refine ⟨H,hH,?_⟩
  intro n L inj F geo
  let h (U : Submodule K (Vec K (d+3))) := planeHeight (U.map L)
  have count (R : ℝ) (hr : 1 ≤ R) :
      CardBound {U ∈ linearDivisors F | h U ≤ R} (H*Real.sqrt R) := by
    rw [Real.sqrt_eq_rpow,show (1/2:ℝ) = 2/(↑(4:ℕ):ℝ) by norm_num]
    exact base n L inj F geo R hr
  have tail := heightTail hH h (linearDivisors F) count
  refine ⟨count,tail,?_⟩
  intro T sub
  let A := T.filter (fun U ↦ h U ≤ 1)
  let B := T.filter (fun U ↦ ¬h U ≤ 1)
  have inside : ↑A ⊆ {U ∈ linearDivisors F | h U ≤ 1} := fun _ hx ↦
    ⟨sub (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have size : (A.card:ℝ) ≤ H := by simpa using ((count _ le_rfl).subset inside).2
  have first : ∑ U ∈ A, (h U)⁻¹ ≤ H := calc
    _ ≤ ∑ _U ∈ A, (1:ℝ) := Finset.sum_le_sum fun U _ ↦ inv_le_one_of_one_le₀ (Height.one_le_mulHeight _)
    _ ≤ _ := by simpa using size
  have other : ∑ U ∈ B, (h U)⁻¹ ≤ 4*H := by
    simpa using tail 1 le_rfl B (fun U hu ↦
      ⟨sub (Finset.mem_filter.mp hu).1,lt_of_not_ge (Finset.mem_filter.mp hu).2⟩)
  have split : (∑ U ∈ A, (h U)⁻¹) + (∑ U ∈ B, (h U)⁻¹) = ∑ U ∈ T, (h U)⁻¹ :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  exact split ▸ (add_le_add first other).trans_eq (by ring)

end DimensionGrowth
