/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilModifiedSpatialInterior
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBiprojectiveBoundary

/-! The biprojective charts for the smoothness test on the actual modified
compactification. Points outside the interior admit nonzero spatial pivots.
The two root charts then cover the entire inverse image, including all
exceptional points of the ambient modification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier
open scoped AlgebraicGeometry
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (m b : ℕ)
local notation "R₁" => CoeffRing k (m+1) (b+1)
local notation "S₁" => Spec (CommRingCat.of (R₁))
local notation "P₁" => projectiveSpaceOver (m+1) (S₁)
local notation "W₁" => projectiveSpaceOver 1 (P₁)
local notation "F₁" => universalPhase k (m+1) (b+1)
local notation "J₁" => modifiedCoverCompactification (R₁) (m+1) (b+1) (Fintype.card k) (poly k (F₁))
local notation "M₁" => universalModifiedCompactification k m b

/-- The coordinates of a point of the specified compactification before
the ambient modification, retaining both projective factors. -/
abbrev universalBiprojectiveProjection : (M₁).space ⟶ (W₁) :=
  pullback.fst (J₁).toBase (parameterOpen k m b).ι ≫
    (modifiedCoverImmersion (R₁) (m+1) (b+1) (Fintype.card k) (poly k (F₁))).imageι ≫
    (phaseModifiedAmbient (R₁) (m+1) (b+1) (Fintype.card k)).hom

@[reassoc] theorem universalBiprojectiveProjection_spatial :
    universalBiprojectiveProjection k m b ≫ ((W₁) ↘ (P₁)) =
      universalModifiedSpatialProjection k m b := by
  simp only [universalBiprojectiveProjection, universalModifiedSpatialProjection,
    modifiedSpatialProjection, Category.assoc]

/-- Inverse image of a biprojective affine chart with a nonzero spatial pivot. -/
abbrev universalBoundaryPivot (i : Fin (m+1)) (j : Fin 2) : (M₁).space.Opens :=
  universalBiprojectiveProjection k m b ⁻¹ᵁ (biprojectiveChart (R₁) (m+1) i.succ j).opensRange

private theorem projectivePointChart {S : Scheme.{0}} (n : ℕ) (x : projectiveSpaceOver n S) :
    ∃ i, x ∈ projectiveSpaceOver.standardChart n S i :=
  TopologicalSpace.Opens.mem_iSup.mp ((projectiveSpaceOver.iSup_standardChart n S).ge (show x ∈ (⊤ : (projectiveSpaceOver n S).Opens) from trivial))

/-- Every point on the actual boundary lies in one of the two root charts
over a nonzero spatial pivot. -/
theorem universalBoundaryPivot_cover (x : (universalModifiedCompactification k m b).space)
    (boundary : x ∉ (M₁).immersion.opensRange) :
    ∃ (i : Fin (m+1)) (j : Fin 2), x ∈ universalBoundaryPivot k m b i j := by
  let spatial := universalModifiedSpatialProjection k m b
  let both := universalBiprojectiveProjection k m b
  have outside : spatial x ∉ projectiveSpaceOver.standardChart (m+1) (S₁) 0 := by
    rwa [universalModifiedInterior_spatialChart] at boundary
  obtain ⟨a, ha⟩ := projectivePointChart (m+1) (spatial x)
  obtain ⟨j, hj⟩ := projectivePointChart 1 (both x)
  cases a using Fin.cases with
  | zero => exact False.elim (outside ha)
  | succ i =>
    refine ⟨i,j,?_⟩
    change both x ∈ (biprojectiveChart (R₁) (m+1) i.succ j).opensRange
    rw [biprojectiveChart_range]
    refine ⟨hj, ?_⟩
    change (both ≫ ((W₁) ↘ (P₁))) x ∈ projectiveSpaceOver.standardChart (m+1) (S₁) i.succ
    rw [show both ≫ ((W₁) ↘ (P₁)) = spatial from universalBiprojectiveProjection_spatial k m b]
    exact ha

/-- Open covering by the verified smooth interior and the spatial-infinity
charts with finite or infinite root coordinate. -/
theorem universalBoundaryPivot_iSup :
    (M₁).immersion.opensRange ⊔ (⨆ (i : Fin (m+1)) (j : Fin 2), universalBoundaryPivot k m b i j) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  by_cases inside : x ∈ (M₁).immersion.opensRange
  · exact Or.inl inside
  · obtain ⟨i,j,h⟩ := universalBoundaryPivot_cover k m b x inside
    exact Or.inr (TopologicalSpace.Opens.mem_iSup.mpr ⟨i,TopologicalSpace.Opens.mem_iSup.mpr ⟨j,h⟩⟩)

end DimensionGrowth.WeilDeformation
