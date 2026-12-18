/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NearPolars
import Mathlib.Tactic

/-! The short difference argument for cubic fibres. Its analytic input
is the projected count for a *fixed* difference in the active span. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth
open SharpNear

def Claim.sharpNeighbours : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (c : ℝ), 0 < c →
    ∃ D > (0:ℝ), ∀ (F : Poly K n) (S : Set (Vec K n)) (B t ρ η : ℝ)
      (C : Submodule K (Vec K n)) (A : Fin m → Submodule K (Vec K n)),
      geoForm 3 F → 1 ≤ B → S ⊆ zeroBox F B → 0 < η → η < ρ → ρ ≤ 1 →
      (finrank K C:ℝ)*ρ < t → (C : Set _) ⊆ singularCone F → (∀ i, A i ≤ C) →
      CardBound (C.mkQ '' S) (c*B^((n:ℝ)-2-t)) →
      let R := B^(1-ρ)
      (∀ h ∈ C, h ∈ integralBox K n R → h ≠ 0 → h ∉ vertex F) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x-y ∈ C → x-y ∈ integralBox K n R → ∃ i, x-y ∈ A i) →
      (∀ i, imageLimit S (A i) R B η c) →
      CardBound S (D*B^((n:ℝ)-2))

theorem Result.sharpNeighbours : Claim.sharpNeighbours := by
  intro K _ _ n m c hc
  obtain ⟨D,hd,polar⟩ := polarCount K n
  have pc := packPos K n
  have dc := diffPos K n
  refine ⟨m*D+(c*packConst K n+m*(diffConst K n*c*packConst K n)),by positivity,?_⟩
  intro F S B t ρ η C A geo hb box he slack smallρ gap sing sub imgs R free types img
  let U (i : Fin m) := integralBoxSpan (A i) R
  let E (i : Fin m) := exceptional F (U i) B
  let T := {x ∈ S | ∀ i, x ∉ E i}
  have ts : T ⊆ S := fun _ hx ↦ hx.1
  have costs (i) : CardBound (E i) (D*B^((n:ℝ)-2)) :=
    polar F (A i) B R geo hb fun h hh ↦ free h (sub i hh)
  have all := cardBound_of_finite_cover (⋃ i, E i) E (fun _ h ↦ Set.mem_iUnion.mp h) costs
  have small (i) : thin (U i) (finrank K (U i)-1) T :=
    thinOfPolar geo.1 (fun _ h ↦ sing (sub i (integralBoxSpan_le _ _ h))) (ts.trans box)
      (fun _ hx ↦ hx.2 i)
  have im (i) : imageLimit T (A i) R B η c :=
    fun h ha hw ne ↦ (img i h ha hw ne).subset
      (Set.image_mono fun _ e ↦ ⟨ts e.1,ts e.2⟩)
  have clean := regular (S:=T) hb hc he slack smallρ gap A sub
    (fun _ hx ↦ (box (ts hx)).1) (imgs.subset (Set.image_mono ts))
    (fun x hx y hy ↦ types x (ts hx) y (ts hy)) small im
  rw [Fintype.card_fin] at all
  rw [add_mul,mul_assoc (m:ℝ) D]
  apply (all.union clean).subset
  intro x hx
  by_cases mem : x ∈ ⋃ i, E i
  · exact Or.inl mem
  · exact Or.inr ⟨hx,fun i h ↦ mem (Set.mem_iUnion.mpr ⟨i,h⟩)⟩

end DimensionGrowth
