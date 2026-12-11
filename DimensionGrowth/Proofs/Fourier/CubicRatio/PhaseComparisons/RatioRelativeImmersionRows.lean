/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralCompactFibreDiagram

/-! Open and closed immersion excision for each relative compact cohomology sheaf. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.RatioLeray
open BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
  etaleModuleExtensionByZero_preservesFiniteLimits etaleModuleExtensionByZero_preservesFiniteColimits
  etaleModuleDirectImage_preservesFiniteColimits_of_isIntegralHom
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {X Z S : Scheme.{0}} (R : Type) [CommRing R] (f : X ⟶ S) (C : CompactificationOf (Over.mk f))
local notation "Sh" Y:arg => EtaleModules.{0,0} R Y
local notation "der" f:arg C:arg => derivedLowerShriek.{0,0} f C R
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (Sh S) i
local notation "up" Y:arg => sheafCompose (Scheme.smallEtaleTopology Y) (ModuleCat.uliftFunctor.{1,0} R)
local notation "push" z:arg => etaleModuleDirectImage.{0,0} R z
local notation "ext₀" o:arg => etaleModuleExtensionByZero.{0,0} R o
local notation "res" o:arg => etaleModuleRestriction.{0,0} R o

private def relativeExactPush {U : Scheme.{0}} (g : U ⟶ S) (K : CompactificationOf (Over.mk g))
    (E : Sh U ⥤ Sh X) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (e : (der g K) ≅ E.rightDerivedFunctorPlus ⋙ (der f C)) (i : ℤ) :
    E ⋙ lowerShriekHomology R f C i ≅ lowerShriekHomology R g K i :=
  Functor.isoWhiskerLeft E (lowerShriekHomologyIsoSingle R f C i) ≪≫
    Functor.isoWhiskerRight (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso E 0) ((der f C) ⋙ (H i)) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor (Sh U) 0) (Functor.isoWhiskerRight e.symm (H i)) ≪≫
    (lowerShriekHomologyIsoSingle R g K i).symm

/-- Compact extension by zero along an open immersion computes the
original relative row with the induced compactification. -/
def openRelativeRowIso {U : Scheme.{0}} (u : U ⟶ X) [IsOpenImmersion u] (i : ℤ) :
    (ext₀ u) ⋙ lowerShriekHomology R f C i ≅ lowerShriekHomology R (u ≫ f) (C.restrictOpen u) i :=
  relativeExactPush R f C (u ≫ f) (C.restrictOpen u) (ext₀ u) (derivedLowerShriekRestrictOpenIso R C u) i

/-- Closed direct image computes the original relative compact row on the
closed subscheme with its induced compactification. -/
def closedRelativeRowIso [QuasiCompact f] (z : Z ⟶ X) [IsClosedImmersion z] (i : ℤ) :
    (push z) ⋙ lowerShriekHomology R f C i ≅ lowerShriekHomology R (z ≫ f) (C.restrictClosed z) i :=
  relativeExactPush R f C (z ≫ f) (C.restrictClosed z) (push z) (derivedLowerShriekRestrictClosedIso R C z) i

end DimensionGrowth.RatioLeray
