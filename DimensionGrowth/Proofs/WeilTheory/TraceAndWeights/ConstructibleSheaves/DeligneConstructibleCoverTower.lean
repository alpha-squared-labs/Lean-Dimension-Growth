/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleFreeCoefficients
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUniversalLevels
public import Mathlib.Algebra.MonoidAlgebra.Module

/-! The complete tower of cohomology of the simultaneous cover over its
finite field is the ordinary dyadic tower after finite-free scalar
extension. This comparison intertwines Frobenius and each deck element. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne.ArithmeticCoverValue
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {F Ω k A : Type} [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [Field k] [Fintype k]
    [CommRing A] [Algebra k A] (r s : A) (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f)) (d : ℤ)
local notation "X" => Spec (.of A)
local notation "Y" => Spec (.of (deckPairRing k r s))
local notation "π" => Spec.algebraMap A (deckPairRing k r s)
local notation "fn" R:arg => ModuleCat.uliftFunctor.{1,0} R ⋙ locallyConstantCoefficient R (Y) ⋙ etaleModuleDirectImage.{0,0} R (π)
local notation "H" R:arg => compactSupportSheafCohomology R f J Ω d
local notation "Φ" R:arg => (fn R) ⋙ (H R)
local notation "dk" R:arg g:arg => Functor.whiskerLeft (ModuleCat.uliftFunctor.{1,0} R) (coefficientFunctionDeckMap R r s g)
local notation "Dk" R:arg g:arg => Functor.whiskerRight (dk R g) (H R)

section Deck
variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (g : PhaseDeck k)
local notation "E₀" => ModuleCat.extendScalars.{0,0,0} ρ
local notation "E₁" => ModuleCat.extendScalars.{0,0,1} ρ
local notation "res₀" => ModuleCat.restrictScalars.{0} ρ
local notation "res₁" => ModuleCat.restrictScalars.{1} ρ
local notation "e" => restrictionIso (Ω := Ω) (k := k) r s f J d ρ
local notation "cmp" => extension (Ω := Ω) (k := k) r s f J d ρ

theorem restrictionIso_deck :
    Functor.whiskerRight (Dk S g) (res₁) ≫ (e).hom = (e).hom ≫ Functor.whiskerLeft (res₀) (Dk R g) :=
  CoefficientSquare.composeRestriction_map (p := fn R) (p' := fn S) (h := H R) (h' := H S)
    (coverFunctionRestrictionIso (k := k) r s ρ) (compactCoefficientSheafIso (Ω := Ω) ρ f J d)
    (dk R g) (dk S g) (coverFunctionRestrictionIso_deck r s ρ g)

theorem extension_deck :
    Functor.whiskerRight (Dk R g) (E₁) ≫ (cmp) = (cmp) ≫ Functor.whiskerLeft (E₀) (Dk S g) :=
  CoefficientSquare.extension_map (v := Φ R) (v' := Φ S) (ModuleCat.extendRestrictScalarsAdj.{0,0,0} ρ)
    (show (E₁) ⊣ (res₁) from ModuleCat.extendRestrictScalarsAdj ρ) (e) _ _
    (restrictionIso_deck (Ω := Ω) r s f J d ρ g)
end Deck

local notation "Λ" => Integral k
local notation "Z₂" => ℤ_[2]
local notation "E₀" => ModuleCat.extendScalars.{0,0,0} (algebraMap Z₂ (Λ))
local notation "E₁" => ModuleCat.extendScalars.{0,0,1} (algebraMap Z₂ (Λ))
local notation "T₀" => EtaleSpecialization.coefficientTower 2
local notation "T₁" => positivePrecision ⋙ EndpointOrthogonality.regularCoefficientDiagram k
local notation "cmp" => extension (Ω := Ω) (k := k) r s f J d (algebraMap Z₂ (Λ))

def universalExtensionIso : (Φ Z₂) ⋙ (E₁) ≅ (E₀) ⋙ (Φ Λ) := by
  have (M : ModuleCat.{0} Z₂) : IsIso ((cmp).app M) :=
    extension_isIso (Ω := Ω) (k := k) r s f J d (MonoidAlgebra.basis (Multiplicative k) Z₂) M
  let := NatIso.isIso_of_isIso_app (cmp)
  exact asIso (cmp)

local notation "b" => universalExtensionIso (Ω := Ω) (k := k) r s f J d
def universalArithmeticTowerIso : ((T₀) ⋙ (Φ Z₂)) ⋙ (E₁) ≅ (T₁) ⋙ (Φ Λ) :=
  CoefficientSquare.diagramExtension (b) (universalLevelTowerIso k).symm
local notation "e" => universalArithmeticTowerIso (Ω := Ω) (k := k) r s f J d

theorem universalArithmeticTowerIso_deck (g : PhaseDeck k) :
    Functor.whiskerRight (Functor.whiskerLeft (T₀) (Dk Z₂ g)) (E₁) ≫ (e).hom =
      (e).hom ≫ Functor.whiskerLeft (T₁) (Dk Λ g) :=
  CoefficientSquare.diagramExtension_map (b) (universalLevelTowerIso k).symm _ _
    (extension_deck (Ω := Ω) r s f J d (algebraMap Z₂ (Λ)) g)

variable (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F = p^q)
local notation "Fr" R:arg => Functor.whiskerLeft (fn R) (compactSupportSheafFrobenius R f J Ω p q card d)
omit [Algebra k A] in
theorem universalArithmeticTowerIso_frobenius :
    Functor.whiskerRight (Functor.whiskerLeft (T₀) (Fr Z₂)) (E₁) ≫ (e).hom =
      (e).hom ≫ Functor.whiskerLeft (T₁) (Fr Λ) :=
  CoefficientSquare.diagramExtension_map (b) (universalLevelTowerIso k).symm _ _
    (extension_frobenius (Ω := Ω) (k := k) r s f J d (algebraMap Z₂ (Λ)) p q card)

end DimensionGrowth.Deligne.ArithmeticCoverValue
