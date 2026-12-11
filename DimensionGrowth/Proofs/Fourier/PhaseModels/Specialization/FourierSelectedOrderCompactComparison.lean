/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierSelectorCoefficientChange
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleSignedLissityWitness
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionUniversalCoefficients

/-! The compact module of the original cut universal tower on the actual
geometric fibre, computed using the positive levels of its character order. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
open KummerSign ArtinSchreierTwist.FiniteCoefficients Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (T : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale A (Cover u)) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Λ" => Integral k
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "val" => (characterOrder ι ψ).val.toRingHom
local notation "X" => Spec (.of A)
local notation "raw" => signedTower (k := k) r u et
local notation "D" => orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight
  ((extendCoeff (X) (π)).obj (signSheaf u et (Λ)))
local notation "up" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (ModuleCat.uliftFunctor.{1,0} (O))

/-- The integral cut tower changes to the same full signed order-valued
tower used for the positive-precision sheaves in the lissity certificate. -/
def selectedSignedOrderDiagramIso :
    ((raw) ⋙ T.selector (Λ)) ⋙ extendCoeff (X) (π) ≅ (D) ⋙ T.selector (O) :=
  Functor.isoWhiskerLeft (raw) (selectorExtendCoeffIso (π) T) ≪≫
    Functor.isoWhiskerRight (signedPrecision_smallOrderIso ι ψ r u et odd) (T.selector (O))

private def liftedScalarIso {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (M : ModuleCat.{0} R) :
    (ModuleCat.extendScalars.{0,0,1} h).obj ((ModuleCat.uliftFunctor.{1,0} R).obj M) ≅
      (ModuleCat.uliftFunctor.{1,0} S).obj ((ModuleCat.extendScalars.{0,0,0} h).obj M) := by
  let N := (ModuleCat.restrictScalars h).obj (ModuleCat.of S S)
  letI := h.toAlgebra
  letI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul (by intro a x; rfl)
  exact ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S N) (ULift.moduleEquiv (R := R) (M := M))).trans
    ULift.moduleEquiv.symm).toModuleIso

variable {V : Scheme.{0}} (t : V ⟶ Spec (.of A)) {Ω : Type} [Field Ω]
    (f : V ⟶ Spec (.of Ω)) (K : CompactificationOf (Over.mk f)) (i : ℕ)
local notation "pb" R:arg => arithmeticPullback t (ModuleCat.{0} R)
local notation "U" => ((raw) ⋙ T.selector (Λ)) ⋙ (pb (Λ))
local notation "G" => ((D) ⋙ T.selector (O)) ⋙ (pb (O))
local notation "H" R:arg => fourierCompactModuleFunctor K.immersion R i
local notation "Q" => DerivedCategory.Plus.singleFunctor _ (0 : ℤ) ⋙
  compactlySupportedCohomologyGroup.{0,0} Ω f K (O) (i : ℤ)

/-- For any fibre map and any compactification, pull back the selected order
tower, take its actual derived compact cohomology and rationalize its inverse
limit. This computes the specialized cut universal compact module. -/
def pulledSelectedOrderCompactIso :
    (ModuleCat.extendScalars.{0,0,1} (val)).obj
      (limit ((selectedOrderDiagram r u T ι ψ et ⋙ etaleModuleInverseImage.{0,0} (O) t) ⋙ (Q))) ≅
      (ModuleCat.uliftFunctor.{1,0} Coeff).obj ((ModuleCat.extendScalars (specialize k ι ψ)).obj
        (limit ((U) ⋙ (H (Λ))))) := by
  let large := ModuleCat.extendScalars.{0,0,1} (val)
  let small := ModuleCat.extendScalars.{0,0,0} (val)
  let lift := ModuleCat.uliftFunctor.{1,0} (O)
  let liftC := ModuleCat.uliftFunctor.{1,0} Coeff
  let e : (U) ⋙ extendCoeff V (π) ≅ (G) :=
    Functor.isoWhiskerLeft ((raw) ⋙ T.selector (Λ)) (extendCoeffPullbackIso t (π)).symm ≪≫
      Functor.isoWhiskerRight (selectedSignedOrderDiagramIso r u T ι ψ et odd) (pb (O))
  let s := characterOrder_linearSection ι ψ odd
  let a : (G) ⋙ (H (O)) ≅ ((U) ⋙ (H (Λ))) ⋙ ModuleCat.extendScalars (π) :=
    Functor.isoWhiskerRight e.symm (H (O)) ≪≫
      Functor.isoWhiskerLeft (U) (splitCompactExtensionIso (π) K.immersion i s.choose s.choose_spec)
  let F := (G) ⋙ (up V) ⋙ (Q)
  let b : (selectedOrderDiagram r u T ι ψ et ⋙ etaleModuleInverseImage.{0,0} (O) t) ⋙ (Q) ≅ positivePrecision ⋙ F :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (positivePrecision ⋙ (D) ⋙ T.selector (O))
      (liftedModuleInverseImage (O) t)) (Q)
  let c : ((G) ⋙ (H (O))) ⋙ lift ≅ F :=
    Functor.isoWhiskerLeft (G) (EndpointOrthogonality.compactModuleComparison (O) Ω f K i)
  let d := HasLimit.isoOfNatIso b ≪≫ Functor.Initial.limitIso positivePrecision F ≪≫
    (HasLimit.isoOfNatIso c).symm ≪≫ (preservesLimitIso lift ((G) ⋙ (H (O)))).symm
  exact large.mapIso d ≪≫ liftedScalarIso (val) _ ≪≫
    liftC.mapIso (small.mapIso (HasLimit.isoOfNatIso a) ≪≫ (characterOrderLimitIso ι ψ odd _).symm)

end DimensionGrowth.Fourier
