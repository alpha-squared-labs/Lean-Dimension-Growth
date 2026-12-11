/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineTopLisse

/-! The one-projection form of compact Künneth used for separated phases.
The isomorphism is on the base scheme, before passage to geometric fibres. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.PhasePair
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits hasSheafify_etaleModules_fourierKernel

variable (Λ : Type) [CommRing Λ] [Finite Λ] {X W P S : Scheme.{0}}

/-- Cohomology sheaf of the compact pushforward of a degree-zero coefficient. -/
abbrev relativeCompactCohomology (f : X ⟶ S) (j : CompactificationOf (Over.mk f))
    (G : EtaleModules.{0,0} Λ X) (i : ℤ) :=
  (DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedLowerShriek.{0,0} f j Λ).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj G))

/-- Projection formula on a single cohomology sheaf with a locally
free coefficient pulled back from the base. -/
def relativeCompactTensorIso (f : X ⟶ S) (j : CompactificationOf (Over.mk f))
    (G : EtaleModules.{0,0} Λ X) (M : EtaleModules.{0,0} Λ S)
    (hM : IsLocallyFreeEtaleModule Λ M) (i : ℤ) :
    relativeCompactCohomology Λ f j (G ⊗ (etaleModuleInverseImage.{0,0} Λ f).obj M) i ≅
      relativeCompactCohomology Λ f j G i ⊗ M := by
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ S) i
  let D := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ X) 0
  let R := derivedLowerShriek.{0,0} f j Λ
  have hf := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage f M hM
  have hg := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith M hM
  have := hf.1; have := hf.2.1; have := hf.2.2
  have := hg.1; have := hg.2.1; have := hg.2.2
  let eL := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
    (MonoidalCategory.tensorRight ((etaleModuleInverseImage.{0,0} Λ f).obj M)) 0).app G
  let eP := (derivedLowerShriekProjectionIso f j M hM).app (D.obj G)
  exact H.mapIso (R.mapIso eL.symm ≪≫ eP) ≪≫
    H.mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso
      (MonoidalCategory.tensorRight M)).app _) ≪≫
    (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso
      (MonoidalCategory.tensorRight M) i).app _

/-- Degreewise compact base change for a finite coefficient ring. -/
def relativeCompactBaseChangeIso {f : X ⟶ S} [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) {g : W ⟶ S} {T : P ⟶ X} {pr : P ⟶ W}
    (sq : IsPullback T pr f g) (G : EtaleModules.{0,0} Λ X) (i : ℤ) :
    relativeCompactCohomology Λ pr (j.baseChange sq) ((etaleModuleInverseImage.{0,0} Λ T).obj G) i ≅
      (etaleModuleInverseImage.{0,0} Λ g).obj (relativeCompactCohomology Λ f j G i) := by
  have : LocallyOfFiniteType pr :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have : IsSeparated pr := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
  have : QuasiCompact pr := MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ W) i
  let I := fun {Y Z : Scheme.{0}} (a : Y ⟶ Z) => etaleModuleInverseImage.{0,0} Λ a
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj G
  have := isIso_derivedLowerShriekBaseChange_app Λ sq j K (isTorsionPlus_of_finite Λ _ K)
  let eT := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (I T) 0).app G
  let R := derivedLowerShriek.{0,0} pr (j.baseChange sq) Λ
  exact H.mapIso (R.mapIso eT.symm ≪≫ (asIso ((derivedLowerShriekBaseChange.{0,0} Λ sq j).app K)).symm) ≪≫
    (etaleModuleInverseImageHomologyIso Λ g _ i).symm

/-- For a cartesian square, integrate a pulled-back coefficient tensor a
locally free coefficient from the base. The first coefficient is unrestricted. -/
def relativeCompactExteriorIso {f : X ⟶ S} [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) {g : W ⟶ S} {T : P ⟶ X} {pr : P ⟶ W}
    (sq : IsPullback T pr f g) (G : EtaleModules.{0,0} Λ X)
    (M : EtaleModules.{0,0} Λ W) (hM : IsLocallyFreeEtaleModule Λ M) (i : ℤ) :
    relativeCompactCohomology Λ pr (j.baseChange sq)
        ((etaleModuleInverseImage.{0,0} Λ T).obj G ⊗ (etaleModuleInverseImage.{0,0} Λ pr).obj M) i ≅
      (etaleModuleInverseImage.{0,0} Λ g).obj (relativeCompactCohomology Λ f j G i) ⊗ M := by
  exact relativeCompactTensorIso Λ pr (j.baseChange sq) ((etaleModuleInverseImage.{0,0} Λ T).obj G) M hM i ≪≫ (relativeCompactBaseChangeIso Λ j sq G i ⊗ᵢ Iso.refl M)

end DimensionGrowth.PhasePair
