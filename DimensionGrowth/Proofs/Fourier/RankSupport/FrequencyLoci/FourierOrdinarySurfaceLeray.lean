/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteModelCurveFibres
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinarySurfaceFibration
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierCompositeCohomology
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteModelCritical

/-! On an affine geometric base curve, only two relative images can
contribute to ordinary degree three. The second image may have arbitrary
closed stalks, even at infinitely many points. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation:max "Γ" V:arg => (sheafSections (Scheme.smallEtaleTopology V) M).obj (op (baseObject V))
local notation:max "L" V:arg => (constantSheaf (Scheme.smallEtaleTopology V) M).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- Ordinary degree three on a scheme over an affine curve vanishes if
the generic second image and the whole third image vanish. -/
theorem fourierOrdinarySurface_leray {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {T C : Scheme.{0}} [IsAffine C] [IrreducibleSpace C] (b : C ⟶ Spec (.of K)) [LocallyOfFiniteType b]
    (dim : topologicalKrullDim C ≤ 1) (f : T ⟶ C) (F : Sheaf T.smallEtaleTopology M)
    (generic : IsZero ((Scheme.pointSmallEtale (geometricPoint (genericPoint C))).sheafFiber.obj
      (underlyingAbelian (((EtaleBaseChange.push f (ZMod 2)).rightDerived 2).obj F))))
    (third : IsZero (((EtaleBaseChange.push f (ZMod 2)).rightDerived 3).obj F)) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian F) 3) := by
  let D := EtaleBaseChange.push f (ZMod 2)
  have := EtaleNearbyCycles.pullback_finiteLimits (R := ZMod 2) f
  have : D.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange f).sheafAdjunctionContinuous M C.smallEtaleTopology T.smallEtaleTopology)
  let e : (etaleBaseChange f).obj (baseObject C) ≅ baseObject T :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 C) f)) (Category.comp_id _)
  let cf : D ⋙ Γ C ≅ Γ T := (sheafSections T.smallEtaleTopology M).mapIso e.op.symm
  have z : IsZero (((D ⋙ Γ C).rightDerived 3).obj F) := by
    apply fourierCompositeCohomology_zero
    intro q hq
    by_cases low : q ≤ 1
    · have bound := fourierAffineCurve_binaryPowerBound b dim 1
      have van := fourierModuleCohomology_zero_of_annihilator ((D.rightDerived q).obj F)
        (m := 2) (d := 1) (by simpa using bound) (coefficientAnnihilator_of_ring _ (ZMod.natCast_self 2))
        (q := 3-q) (by omega)
      exact ModuleCat.isZero_iff_subsingleton.mpr
        (EndpointOrthogonality.geometricModuleDerivedSections _ (3-q)).addCommGroupIsoToAddEquiv.injective.subsingleton
    · rcases (by omega : q = 2 ∨ q = 3) with rfl | rfl
      · have van := geometricCurveClosedStalks_positive b dim _ generic 0
        exact ModuleCat.isZero_iff_subsingleton.mpr
          (EndpointOrthogonality.geometricModuleDerivedSections ((D.rightDerived 2).obj F) 1).addCommGroupIsoToAddEquiv.injective.subsingleton
      · exact ((Γ C).map_isZero third).of_iso ((Γ C).rightDerivedZeroIsoSelf.app _)
  have hz := z.of_iso (((Functor.rightDerivedIsoOfNatIso cf 3).app F).symm)
  have van := ModuleCat.isZero_iff_subsingleton.mp hz
  exact (EndpointOrthogonality.geometricModuleDerivedSections F 3).addCommGroupIsoToAddEquiv.symm.injective.subsingleton

/-- Constant binary cohomology agrees between the module sections used by
Leray and the larger abelian category of the finite model test. -/
def fourierFiniteModel_constantCohomology (T : Scheme.{0}) (q : ℕ) :
    Sheaf.H.{0} (underlyingAbelian (L T)) q ≃+
      Sheaf.H.{1} ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod 2)))) q := by
  let J := T.smallEtaleTopology
  let V := sheafCompose J AddCommGrpCat.uliftFunctor.{1,0}
  have : J.PreservesSheafification AddCommGrpCat.uliftFunctor.{1,0} := (EtaleSiteComparison.smallEtaleCoefficientLiftProperties T).1
  let c := (sheafComposeNatIso J AddCommGrpCat.uliftFunctor.{1,0}
    (sheafificationAdjunction J AddCommGrpCat.{0}) (sheafificationAdjunction J AddCommGrpCat.{1})).app
      ((Functor.const T.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod 2)))
  let eq := V.mapIso (constantUnderlyingAbelian (X := T) (ModuleCat.of (ZMod 2) (ZMod 2))) ≪≫ c.symm
  exact (EtaleSiteComparison.smallEtaleClassLift (underlyingAbelian (L T)) q).trans
    ((Sheaf.functorH.{1} J q).mapIso eq).addCommGroupIsoToAddEquiv

end DimensionGrowth
