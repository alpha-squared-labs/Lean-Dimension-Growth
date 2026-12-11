/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityModuleUniverseLift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityTorsionCoefficientDiagram
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceDerivedTower

/-! The small relative integral computation and Tag 0F7H on the same
compactification, including the full coefficient diagram. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleSiteComparison EtaleCompactSections EtaleBaseChange EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X B : Scheme.{0}} {p : X ⟶ B} (C : TauCeti.Compactification p) (R : Type) [CommRing R]
local instance compactImageLiftLimits : HasLimitsOfSize.{1,1} (ModuleCat.{1} R) := ModuleCat.hasLimitsOfSize.{1,1,1,0}
local instance compactImageLiftInjectives (S : Scheme.{0}) : EnoughInjectives (EtaleModules.{0,0} R S) := etaleModules_enoughInjectives.{0,0} R S
local notation "L" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (ModuleCat.uliftFunctor.{1,0} R)
local notation "Sg" Z:arg d:arg => DerivedCategory.Plus.singleFunctor (ModSheaf Z R) d
local notation "Bg" Z:arg d:arg => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R Z) d
local notation "Shriek" => derivedLowerShriek.{0,0} p (stacksCompactification C) R

/-- The chosen small-site compact image agrees with Stacks after lifting
coefficients. This comparison holds on all sheaves before any torsion cut. -/
@[no_expose] def compactImageCoefficientLift :
    liftedSingle R X ⋙ (Shriek) ≅ chartCompactImage C R ⋙ derivedModuleLift R B := by
  let E : EtaleModules.{0,0} R X ⥤ EtaleModules.{0,0} R C.Xbar := etaleModuleExtensionByZero.{0,0} R C.j
  let U := EtaleCompactSections.extensionByZero C.j R
  let Q := etaleModuleDerivedDirectImage.{0,0} R C.p
  have : E.Additive := etaleModuleExtensionByZero_additive.{0,0} R C.j
  have : E.PreservesHomology := stacksModuleExtensionPreservesHomology C.j R
  have : PreservesFiniteLimits E := Functor.preservesFiniteLimits_of_preservesHomology (C := EtaleModules.{0,0} R X) (D := EtaleModules.{0,0} R C.Xbar) E
  have : PreservesFiniteColimits E := Functor.preservesFiniteColimits_of_preservesHomology (C := EtaleModules.{0,0} R X) (D := EtaleModules.{0,0} R C.Xbar) E
  let a := Functor.isoWhiskerLeft (L X) (Functor.isoWhiskerRight (exactDerivedSingle E) Q)
  let b := Functor.isoWhiskerRight (coefficientLiftStacksModuleExtensionByZero C.j R)
    ((Bg C.Xbar 0) ⋙ Q)
  let c := Functor.isoWhiskerLeft U (Functor.isoWhiskerRight (moduleLiftSingle R C.Xbar 0).symm Q)
  let d := Functor.isoWhiskerLeft (U ⋙ (Sg C.Xbar 0)) (moduleLiftDerivedPush R C.p).symm
  exact a ≪≫ b ≪≫ c ≪≫ d

/-- Concentration and its coefficient transitions on the small site imply
the same single-degree comparison for the actual derived lower shriek. -/
@[no_expose] def compactDerivedTowerShift {J : Type*} [Category* J] (D : J ⥤ ModSheaf X R)
    (G : J ⥤ ModSheaf B R) (n : ℤ) (e : D ⋙ chartCompactImage C R ≅ G ⋙ (Sg B n)) :
    D ⋙ liftedSingle R X ⋙ (Shriek) ≅ G ⋙ (L B) ⋙ (Bg B n) :=
  Functor.isoWhiskerLeft D (compactImageCoefficientLift C R) ≪≫
    Functor.isoWhiskerRight e (derivedModuleLift R B) ≪≫
    Functor.isoWhiskerLeft G (moduleLiftSingle R B n)

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "P" => MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l)
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "C" => freeSpaceLineModel (Alg k) (R) f
local notation "Λ" => Integral k
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

/-- On the closed incidence chart, the genuine derived lower shriek over
the integral group ring is the residual tower in degree `2*f`. -/
@[no_expose] def closedIncidence_stacksDerivedTower :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    fourierIntegralLevelDiagram (k := k) (P) ⋙ liftedSingle (Λ) _ ⋙
        derivedLowerShriek.{0,0} _ (stacksCompactification (C)) (Λ) ≅
      fourierIntegralLevelDiagram (k := k) (r) ⋙
        sheafCompose (B).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ)) ⋙
        DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (Λ) (B)) (2*f : ℕ) := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact compactDerivedTowerShift (C) (Λ) _ _ _ (E.closedIncidence_derivedSheafTower h l D)

end DimensionGrowth.Endpoint
