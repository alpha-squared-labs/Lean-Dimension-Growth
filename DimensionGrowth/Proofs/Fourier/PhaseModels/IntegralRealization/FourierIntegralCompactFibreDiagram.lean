/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedIntegralStratumRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTowerLevels
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilLisseParameterFibres

/-! Stalks of an entire integral torsion diagram are the original compact
modules of the cartesian fibre, compatibly with all reduction maps. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (R : Type) [CommRing R] {X Y W V : Scheme.{0}}
  {f : X ⟶ Y} (j : CompactificationOf (Over.mk f)) {g : W ⟶ Y} {t : V ⟶ X} {p : V ⟶ W}
  (sq : IsPullback t p f g) {I : Type} [SmallCategory I]
  (T : I ⥤ EtaleModules.{0,0} R X)
  (tors : ∀ a,isTorsionPlus.{0,0} R X ((DerivedCategory.Plus.singleFunctor _ 0).obj (T.obj a)))
local notation "sing" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "pb" g:arg => etaleModuleInverseImage.{0,0} R g
local notation "shr" f:arg j:arg => derivedLowerShriek.{0,0} f j R
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor _ i

/-- The compact cartesian base change isomorphism is natural in all arrows
of an integral tower even when the coefficient order is infinite. -/
def integralCompactDiagram_baseChange (i : ℤ) :
    (T ⋙ lowerShriekHomology R f j i) ⋙ (pb g) ≅
      (T ⋙ (pb t)) ⋙ multiplierCompactDegree R p (j.baseChange sq) i := by
  let A := (isTorsionPlus.{0,0} R X).lift (T ⋙ sing) tors
  let e := (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso (pb g) i).symm ≪≫
    Functor.isoWhiskerRight (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso (pb g)).symm (H i)
  let c := Functor.isoWhiskerLeft A (derivedLowerShriekBaseChangeIso R sq j)
  let a := Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (pb t) 0
  exact Functor.isoWhiskerRight (Functor.isoWhiskerLeft T (lowerShriekHomologyIsoSingle R f j i)) _ ≪≫
    Functor.isoWhiskerLeft (T ⋙ (sing) ⋙ (shr f j)) e ≪≫ Functor.isoWhiskerRight c (H i) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft T a) ((shr p (j.baseChange sq)) ⋙ (H i))

variable (B : BigEtaleSite.{0}) (Z : B.Scheme) (a : Z.obj ⟶ Y) (x : GeometricPoint Z.obj)
local notation "pt" => (x.map a).hom
local notation "sq₀" => IsPullback.of_hasPullback f (pt)
local notation "fst₀" => pullback.fst f (pt)
local notation "snd₀" => pullback.snd f (pt)
local notation "Γ" => etaleModuleGlobalSections.{0,0} R (Spec (.of x.residueField))
local notation "E" => SmallEtale.sheafEquiv B Z.obj Z.property (ModuleCat.{1} R)
local notation "st" => etaleModuleStalkFunctor.{0,1,0} B Z R x

private def stratumFibreEvaluation : (pb a) ⋙ (E).inverse ⋙ (st) ≅ (pb (pt)) ⋙ (Γ) := by
  let P := (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} R)
  let one : (E).inverse ⋙ (st) ≅ P :=
    Functor.isoWhiskerLeft (E).inverse (sheafEquivCompSheafFiberIso.{0,1,0} B Z R x).symm ≪≫
      Functor.isoWhiskerRight (E).counitIso P
  let two : (pb x.hom) ⋙ (Γ) ≅ P := etaleModuleInverseImageGlobalSectionsIsoSheafFiber.{0,0} R x.residueField x.hom ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf _ _) ((Scheme.pointSmallEtale x.hom).uliftPresheafFiberIso (A:=ModuleCat.{1} R))
  exact Functor.isoWhiskerLeft (pb a) (one ≪≫ two.symm) ≪≫
    Functor.isoWhiskerRight (etaleModuleInverseImageCompIso.{0,0} R x.hom a).symm (Γ)

/-- The stratum comparison computes the compact module of the true
geometric fibre, without taking a separate isomorphism at each precision. -/
@[no_expose] def integralCompactDiagram_stratumFibre (i : ℤ) :
    ((T ⋙ lowerShriekHomology R f j i) ⋙ (pb a) ⋙ (E).inverse) ⋙ (st) ≅
      (T ⋙ (pb (fst₀))) ⋙ (sing) ⋙ compactlySupportedCohomologyGroup.{0,0}
        x.residueField (snd₀) (j.baseChange (sq₀)) R i := by
  exact Functor.isoWhiskerLeft (T ⋙ lowerShriekHomology R f j i) (stratumFibreEvaluation R B Z a x) ≪≫
    Functor.isoWhiskerRight (integralCompactDiagram_baseChange R j (sq₀) T tors i) (Γ) ≪≫
    Functor.isoWhiskerLeft (T ⋙ (pb (fst₀))) (geometricCompactDegreeModuleIso R x.residueField (snd₀) (j.baseChange (sq₀)) i).symm

end DimensionGrowth.Fourier
