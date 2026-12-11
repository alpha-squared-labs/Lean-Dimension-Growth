/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierCleanIsoTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineFourierKernel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyFreeInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportFunctoriality.BoundedBelowCompositionToDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProjectionFormulaProp

/-! Composition of canonical forget-supports comparisons in a Cartesian
square of successive coordinate integrals. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "Cpt" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
local notation "cmp" f:arg j:arg => derivedLowerShriekToDirectImage.{0,0} Λ f j
local notation "Dplus" S:arg => DerivedCategory.Plus (EtaleModules.{0,0} Λ S)

section Composition
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace Z] [QuasiSeparatedSpace Z] [IsSeparated f] [LocallyOfFiniteType f]
    [IsSeparated g] [LocallyOfFiniteType g] (jf : CompactificationOf (Over.mk f))
    (jg : CompactificationOf (Over.mk g)) (j : CompactificationOf (Over.mk (f ≫ g)))
/-- For two stages it suffices to know the canonical comparison at the
first input and at its compact direct image in the second stage. -/
theorem coordinateComparison_comp (K : Dplus X) (hf : IsIso ((cmp f jf).app K))
    (hg : IsIso ((cmp g jg).app ((Cpt f jf).obj K))) :
    IsIso ((cmp (f ≫ g) j).app K) := by
  let e := asIso ((cmp f jf).app K)
  have := (NatTrans.isIso_app_iff_of_iso (cmp g jg) e).1 hg
  let Kt : (isTorsionPlus.{0,0} Λ X).FullSubcategory := ⟨K,isTorsionPlus_of_finite Λ _ K⟩
  rw [← derivedLowerShriekCompIso_hom_comp_toDirectImage Λ f g jf jg j Kt]
  infer_instance
end Composition

section Square
variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : X' ⟶ X} {b : Y' ⟶ Y} (sq : IsPullback a f' f b) (j : CompactificationOf (Over.mk f))
    (N : EtaleModules.{0,0} Λ Y') (free : IsLocallyFreeEtaleModule Λ N)
local notation "I" => etaleModuleInverseImage.{0,0} Λ f'
local notation "T" h:arg => etaleModuleDerivedTensorRight Λ _ h

/-- Carry a second locally free kernel through the compact integration of
the first coordinate and identify the result after parameter base change. -/
def coordinateIntegral_pullbackTwistIso (K : Dplus X) :
    (Cpt f' (j.baseChange sq)).obj
      ((T (isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ f' free))).obj
        ((P a).obj K)) ≅
    (T (isExactTensorRight_of_isLocallyFreeEtaleModule free)).obj ((P b).obj ((Cpt f j).obj K)) := by
  let hn := isExactTensorRight_of_isLocallyFreeEtaleModule free
  let hp := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ f' free)
  let proj := (isoOfIsTorsionPlusι ((derivedLowerShriekProjectionFormula Λ) f' (j.baseChange sq) N free hn hp).some).app
    ((P a).obj K)
  let base := (isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ sq j)).app K
  exact proj ≪≫ (T hn).mapIso base.symm
end Square

end DimensionGrowth.Fourier
