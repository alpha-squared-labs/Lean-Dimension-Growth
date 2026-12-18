/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Sharp.EightLinear
import Mathlib.Tactic

/-! Combining estimates in the original short-free box. -/
@[expose] public noncomputable section
namespace DimensionGrowth

def shortRange (K : Type) [Field K] [NumberField K] (n : ℕ) (P : Poly K n → Prop) : Prop :=
  ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ P F ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B))

namespace shortRange

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {P Q : Poly K n → Prop}

theorem lift (e : sharp K n (fun F _ ↦ P F)) : shortRange K n P :=
  ⟨1,le_rfl,SharpEight.restrict e (fun _ _ _ h ↦ h.1)⟩

theorem restrict (e : shortRange K n P) (sub : ∀ F, geoForm 3 F → Q F → P F) : shortRange K n Q := by
  obtain ⟨M,hM,c⟩ := e
  exact ⟨M,hM,SharpEight.restrict c (fun F _ geo h ↦ ⟨sub F geo h.1,h.2⟩)⟩

theorem join (p : shortRange K n P) (q : shortRange K n Q) :
    shortRange K n (fun F ↦ P F ∨ Q F) := by
  obtain ⟨M,hM,c⟩ := p
  obtain ⟨N,_,d⟩ := q
  obtain ⟨C,pos,count⟩ := SharpHeavy.join c d
  refine ⟨max M N,hM.trans (le_max_left ..),C,pos,?_⟩
  rintro F geo B two ⟨cases,low,free⟩
  have shrink {r : ℝ} (h : r ≤ max M N) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
  apply count F geo B two
  exact cases.imp (fun a ↦ ⟨a,low,shrink (le_max_left ..)⟩) (fun b ↦ ⟨b,low,shrink (le_max_right ..)⟩)

end shortRange
end DimensionGrowth
