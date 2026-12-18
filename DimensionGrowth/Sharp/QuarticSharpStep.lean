/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowFamily
public import DimensionGrowth.Sharp.QuarticControlled
public import DimensionGrowth.Sharp.QuarticVertex
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth
open SharpTest


open SharpPlane

def Claim.quarticConicTest : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ L > (0:ℝ),
    ∀ {n : ℕ} {F : Poly K n}, 8 ≤ n → geoForm 4 F → (∀ v ∈ vertex F, v = 0) →
      conicTest F (frameBudget n) L

theorem Result.quarticConicTest : Claim.quarticConicTest := by
  intro K _ _
  obtain ⟨L,pos,count⟩ := sharpChowFamily K
  refine ⟨L,pos,?_⟩
  intro n F size geo full
  obtain ⟨V,c,d,test⟩ := quarticPairTest size geo full
  refine ⟨V,c,d,?_⟩
  intro z _ out U good b
  have sectionGeo : geoForm 4 (linearPullback (frameEmbedding b) F) :=
    Classical.byContradiction (fun h ↦ good ⟨4,_,frameRange b,h⟩)
  exact count _ sectionGeo (test z out b)

def Claim.quarticSharpStep : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 6 ≤ d →
    sharpHypersurfaceAt K (d-1) 4 → sharpHypersurfaceAt K d 4

theorem Result.quarticSharpStep : Claim.quarticSharpStep := by
  intro K _ _ d hd prev
  obtain ⟨L,pos,conics⟩ := quarticConicTest K
  obtain ⟨C,hC,count⟩ := quarticControlled K d (frameBudget (d+2)) L (by omega) pos
  obtain ⟨D,hD,reduce⟩ := quarticVertex K d (by omega) (fun _ ↦ prev)
  refine ⟨max C D,hC.trans_le (le_max_left ..),?_⟩
  intro F geo B big
  have bp : 0 < B := by linarith
  by_cases full : ∀ v ∈ vertex F, v = 0
  · have lines := quarticLineTest (by omega : 8 ≤ d+2) geo full
    exact (count F geo full lines (conics (by omega) geo full) B big).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  push Not at full
  exact (reduce F geo full B big).weaken
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end DimensionGrowth
