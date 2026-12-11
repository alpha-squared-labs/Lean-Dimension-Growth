/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootPivotSmooth

/-! Local tests confined to genuine double infinity. The finite-root
charts and the original spatial affine open already have smooth boundary
intersections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Descent using arbitrary open immersions. This permits the chart
sources produced by the actual terminal Jacobian localizations. -/
theorem smoothBoundarySums_of_chartNeighborhoods {T S : Scheme.{0}} (U : T.Opens) (f : T ⟶ S)
    (checks : ∀ x : T, ∃ (V : Scheme.{0}) (u : V ⟶ T), IsOpenImmersion u ∧ x ∈ Set.range u ∧
      smoothBoundarySums (u ⁻¹ᵁ U) (u ≫ f)) : smoothBoundarySums U f := by
  intro t
  let D := t.sup (reducedBoundaryComponent U)
  apply smoothClosed_of_ambientOpens D f
  intro x
  obtain ⟨V,u,op,hx,h⟩ := checks x
  have restricted : Smooth ((D.comap u).subschemeι ≫ u ≫ f) := by
    rcases boundarySum_on_open u U t with absent | ⟨s,hs⟩
    · change Smooth (((t.sup (reducedBoundaryComponent U)).comap u).subschemeι ≫ u ≫ f)
      rw [absent]
      infer_instance
    · change Smooth (((t.sup (reducedBoundaryComponent U)).comap u).subschemeι ≫ u ≫ f)
      rw [hs]
      exact h s
  refine ⟨u.opensRange,hx,?_⟩
  have localSmooth := smoothClosed_on_open (D.comap u) (u ≫ f) u.isoOpensRange.inv
  rw [←Scheme.IdealSheafData.comap_comp,Scheme.Hom.isoOpensRange_inv_comp,
    ←Category.assoc u.isoOpensRange.inv,Scheme.Hom.isoOpensRange_inv_comp] at localSmooth
  exact localSmooth

variable (k : Type) [Field k] [Fintype k] (m b : ℕ)
local notation "R₀" => CoeffRing k (m+1) (b+1)
local notation "S₀" => Spec (CommRingCat.of (R₀))
local notation "P₀" => projectiveSpaceOver (m+1) (S₀)
local notation "M₀" => universalModifiedCompactification k m b
local notation "U₀" => (M₀).immersion.opensRange
local notation "F₀" => (M₀).toBase
local notation "both₀" => universalBiprojectiveProjection k m b
local notation "space₀" => universalModifiedSpatialProjection k m b

/-- It suffices to check only neighborhoods of points lying over both
original hyperplanes at infinity. Every other point of the global modified
compactification is discharged using the original affine interior or its
finite-root pivot. -/
theorem universalBoundarySmooth_of_doubleInfinity
    (checks : ∀ (a : Fin (m+1)) (x : (M₀).space), x ∈ universalBoundaryPivot k m b a 1 →
      (space₀) x ∉ projectiveSpaceOver.standardChart (m+1) (S₀) 0 →
      (both₀) x ∉ projectiveSpaceOver.standardChart 1 (P₀) 0 →
      ∃ (V : Scheme.{0}) (u : V ⟶ (M₀).space), IsOpenImmersion u ∧ x ∈ Set.range u ∧
        smoothBoundarySums (u ⁻¹ᵁ (U₀)) (u ≫ (F₀))) : universalBoundarySmooth k m b := by
  apply smoothIntersections_of_finiteSums
  intro t _
  apply (smoothBoundarySums_of_chartNeighborhoods (U₀) (F₀) ?_) t
  intro x
  by_cases inside : x ∈ U₀
  · exact ⟨_,(U₀).ι,inferInstance,⟨⟨x,inside⟩,rfl⟩,smoothBoundarySums_interior (U₀) (F₀) (modifiedInteriorSmooth k m b)⟩
  obtain ⟨a,j,h⟩ := universalBoundaryPivot_cover k m b x inside
  have spatial : (space₀) x ∉ projectiveSpaceOver.standardChart (m+1) (S₀) 0 := by
    rwa [universalModifiedInterior_spatialChart] at inside
  by_cases finiteRoot : (both₀) x ∈ projectiveSpaceOver.standardChart 1 (P₀) 0
  · let W := universalBoundaryPivot k m b a 0
    have hx : x ∈ W := by
      change (both₀) x ∈ (biprojectiveChart (R₀) (m+1) a.succ 0).opensRange
      change (both₀) x ∈ (biprojectiveChart (R₀) (m+1) a.succ j).opensRange at h
      rw [biprojectiveChart_range] at h ⊢
      exact ⟨finiteRoot,h.2⟩
    exact ⟨_,W.ι,inferInstance,⟨⟨x,hx⟩,rfl⟩,finiteRootPivot_smoothBoundarySums k m b a⟩
  · fin_cases j
    · change (both₀) x ∈ (biprojectiveChart (R₀) (m+1) a.succ 0).opensRange at h
      rw [biprojectiveChart_range] at h
      exact (finiteRoot h.1).elim
    · exact checks a x h spatial finiteRoot

end DimensionGrowth.WeilDeformation
