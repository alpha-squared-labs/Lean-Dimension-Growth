/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterExcisionRows
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequenceSerre

/-! All ambient compact rows of a complementary pair have finite lisse
levels wherever the rows of its two parts have finite lisse levels. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 210000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {W Y U Z : Scheme.{0}} (g : W ⟶ Y) (J : CompactificationOf (Over.mk g))
  (u : U ⟶ W) [IsOpenImmersion u] (z : Z ⟶ W) [IsClosedImmersion z]
  (cover : Set.range u.base = (Set.range z.base)ᶜ)
  (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) W) (x : GeometricPoint Y)
local notation "O" => ↥(characterOrder ι ψ)
local notation "row" q:arg => lowerShriekHomology (O) g J (q)
local notation "lf" T:arg => FiniteLissePrecisionAt ι ψ x (T)
local notation "F" => (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))

include cover in
/-- Closure under open–closed localization, simultaneously at each precision. -/
theorem finiteLissePrecision_excisionAmbient
    (lo : ∀ q : ℤ, lf ((D ⋙ etaleModuleOpenPart (O) u) ⋙ row q))
    (lc : ∀ q : ℤ, lf ((D ⋙ etaleModuleClosedPart (O) z) ⋙ row q))
    (i : ℤ) : lf (D ⋙ row i) := by
  let E := derivedLowerShriek.{0,0} g J (O)
  let Lc : ObjectProperty (EtaleModules.{0,0} (O) Y) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} Y.smallEtaleTopology (O)
  let P : ObjectProperty (EtaleModules.{0,0} (O) Y) := AddCommGrpCat.isFinite.inverseImage ((F) ⋙ forget₂ (ModuleCat.{1} (O)) AddCommGrpCat.{1})
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  have : Lc.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf _ _
  have : AB5OfSize.{0,0} (ModuleCat.{1} (O)) := AlgebraicGeometry.aB5OfSize_moduleCat_of_univLE.{0,1,0} (O)
  have : PreservesFiniteLimits (F) := inferInstance
  have : P.IsWeakSerreClass := ObjectProperty.isWeakSerreClass_inverseImage _ _
  let seq t := moduleOpenClosedShortComplex_shortExact (O) u z cover (D.obj t)
  exact ⟨fun t ↦ prop_singleHomology_X₂_of_shortExact E Lc (seq t)
    (fun q ↦ (lo q).lisse t) (fun q ↦ (lc q).lisse t) i, fun t ↦ prop_singleHomology_X₂_of_shortExact E P (seq t)
    (fun q ↦ (lo q).finite t) (fun q ↦ (lc q).finite t) i⟩

end DimensionGrowth.Deligne
