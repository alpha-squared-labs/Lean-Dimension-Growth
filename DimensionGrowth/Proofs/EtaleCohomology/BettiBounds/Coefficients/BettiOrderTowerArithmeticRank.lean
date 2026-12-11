/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterOrderRationalization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyRestrictScalars

/-! Restriction to dyadic integers commutes with the absolute compact
cohomology diagram on the geometric chart, including all transition maps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance {R : Type} [CommRing R] : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} R) :=
  (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R:=R)).has_limits_of_shape ℕᵒᵖ

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω))
    (j : CompactificationOf (Over.mk f)) (i : ℕ)
local notation "Γ" R:arg => etaleModuleGlobalSections.{0,0} R (Spec (.of Ω))
local notation "H" R:arg => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X) (0:ℤ) ⋙
  compactlySupportedCohomologyGroup.{0,0} Ω f j R (i:ℤ)

def geometricCompact_atPoint (R : Type) [CommRing R] :
    H R ≅ lowerShriekHomology R f j i ⋙ Γ R :=
  geometricCompactDegreeModuleIso R Ω f j i ≪≫
    Functor.isoWhiskerRight (lowerShriekHomologyIsoSingle R f j i).symm (Γ R)

variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)

def geometricCompact_restrictScalars :
    (H S) ⋙ ModuleCat.restrictScalars.{1} ρ ≅ etaleModuleRestrictScalars ρ X ⋙ H R :=
  Functor.isoWhiskerRight (geometricCompact_atPoint f j i S) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (etaleModuleGlobalSectionsRestrictScalars ρ (Spec (.of Ω))) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (lowerShriekHomologyRestrictScalarsIso ρ f j i).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (geometricCompact_atPoint f j i R).symm

def geometricCompact_restrictLimit (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} S X) :
    (ModuleCat.restrictScalars.{1} ρ).obj (limit (T ⋙ H S)) ≅
      limit (T ⋙ etaleModuleRestrictScalars ρ X ⋙ H R) :=
  preservesLimitIso _ _ ≪≫ HasLimit.isoOfNatIso (Functor.isoWhiskerLeft T (geometricCompact_restrictScalars f j i ρ))

open EllipticArtinSchreier
open scoped TensorProduct
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "K" => ↥(characterCoefficientField ι ψ)
local notation "res" => ModuleCat.restrictScalars.{1} (algebraMap ℤ_[2] (O))
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])
local notation "dyadic" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) X
variable (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} ↥(characterOrder ι ψ) X)

/-- Rationalizing the restricted diagram multiplies the original compact rank
by the degree of the character field, for every cohomological degree. -/
theorem multiplierCompactOrderRank_dyadic :
    Module.finrank ℚ_[2] ((rat).obj (limit (T ⋙ (dyadic) ⋙ H ℤ_[2]))) =
      Module.finrank ℚ_[2] (K) * multiplierCompactOrderRank ι ψ f j i T := by
  let A := limit (T ⋙ H (O))
  let := (orderToCharacterField ι ψ).toAlgebra
  let : Module ℤ_[2] A := Module.compHom A (algebraMap ℤ_[2] (O))
  let : IsScalarTower ℤ_[2] (O) A := IsScalarTower.of_compHom ℤ_[2] (O) A
  let b := geometricCompact_restrictLimit f j i (algebraMap ℤ_[2] (O)) T
  rw [← ((rat).mapIso b).toLinearEquiv.finrank_eq]
  exact orderModule_rationalRank ι ψ A

end DimensionGrowth.BettiPhaseGraph
