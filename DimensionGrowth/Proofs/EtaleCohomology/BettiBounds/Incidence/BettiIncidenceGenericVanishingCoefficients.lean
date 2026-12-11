/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionSpecialization
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Spatial extension by zero on an arbitrary cartesian model of a
specialized open. The boundary uses the reduced closed complement. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace DimensionGrowth.BettiIncidenceBaseChange

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def reducedSpatialBoundary {U P : Scheme.{u}} (j : U ⟶ P) [IsOpenImmersion j] : P.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨(Set.range j.base)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩

theorem reducedSpatialBoundary_ranges {U P : Scheme.{u}} (j : U ⟶ P) [IsOpenImmersion j] :
    Set.range j.base = (Set.range (reducedSpatialBoundary j).subschemeι.base)ᶜ := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  simp only [reducedSpatialBoundary, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact (compl_compl _).symm

theorem cartesianSpatialOpen_range {V U W S : Scheme.{u}} (a : V ⟶ U) (b : V ⟶ W)
    (j : U ⟶ S) (g : W ⟶ S) (cart : IsPullback a b j g) : Set.range b.base = g ⁻¹' Set.range j.base := by
  let c := cart.isoPullback
  have eq : c.hom ≫ pullback.snd j g = b := cart.isoPullback_hom_snd
  change Set.range b = g ⁻¹' Set.range j
  rw [← eq]
  change Set.range ((pullback.snd j g) ∘ c.hom) = _
  rw [Set.range_comp, c.hom.surjective.range_eq, Set.image_univ, Scheme.Pullback.range_snd]

/-- Mapping a complement point of a pullback of an open misses the original
open. The model of the closed complement may be chosen independently. -/
theorem spatialComplement_disjoint {V U W S D : Scheme.{u}} (a : V ⟶ U) (b : V ⟶ W)
    (j : U ⟶ S) (g : W ⟶ S) (cart : IsPullback a b j g)
    (i : D ⟶ W) (ranges : Set.range b.base = (Set.range i.base)ᶜ) :
    Disjoint (Set.range (i ≫ g).base) (Set.range j.base) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ mem
  have inOpen : i z ∈ Set.range b.base := (cartesianSpatialOpen_range a b j g cart).ge mem
  rw [ranges] at inOpen
  exact inOpen ⟨z,rfl⟩

/-- Spatial extension by zero after pulling back along a cartesian open
square, with all four actual maps specified. -/
def spatialExtension_cartesianIso {V U W S : Scheme.{u}} (a : V ⟶ U) (b : V ⟶ W)
    [IsOpenImmersion b] (j : U ⟶ S) [IsOpenImmersion j] (g : W ⟶ S)
    (cart : IsPullback a b j g) (L : Sheaf U.smallEtaleTopology Ab.{u+1}) :
    (extensionByZero.{u,0} b).obj ((smallEtalePullbackAb a).obj L) ≅
      (smallEtalePullbackAb g).obj ((extensionByZero.{u,0} j).obj L) := by
  let E := (extensionByZero.{u,0} j).obj L
  let N := (smallEtalePullbackAb g).obj E
  let i := (reducedSpatialBoundary b).subschemeι
  have ranges := reducedSpatialBoundary_ranges b
  have hdis := spatialComplement_disjoint a b j g cart i ranges
  have z₁ : IsZero ((smallEtalePullbackAb (i ≫ g)).obj E) :=
    (isZero_etaleAbelianInverseImage_extensionByZero_of_disjoint.{u,0} _ j hdis L).of_iso
      ((smallEtalePullbackAbIsoEtaleAbelianInverseImage _).app E)
  have z₂ : IsZero ((smallEtalePullbackAb i).obj N) := z₁.of_iso ((smallEtalePullbackAbCompIso i g).app E)
  have : IsIso ((extensionByZeroAdj.{u,0} b).counit.app N) :=
    isIso_counit_of_isZero_inverseImage i b ranges N (z₂.of_iso ((smallEtalePullbackAbIsoEtaleAbelianInverseImage i).app N).symm)
  let o := ((smallEtalePullbackAbIsoEtaleRestriction b).app N).symm ≪≫
    restrictionAlongSquareIso b g a j cart.w.symm E ≪≫ (smallEtalePullbackAb a).mapIso
      (((smallEtalePullbackAbIsoEtaleRestriction j).app E) ≪≫ (asIso ((extensionByZeroAdj.{u,0} j).unit.app L)).symm)
  exact (extensionByZero.{u,0} b).mapIso o.symm ≪≫ asIso ((extensionByZeroAdj.{u,0} b).counit.app N)

end DimensionGrowth.BettiIncidenceBaseChange
