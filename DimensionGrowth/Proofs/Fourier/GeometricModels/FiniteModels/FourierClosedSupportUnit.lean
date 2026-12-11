/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierGraphSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactPlusHomologyComposition

/-! The natural closed restriction of a compact pushforward. Off the
open complement the canonical localization map is invertible. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
local notation "A" => EtaleModules.{0,0} Λ X
local notation "I" => etaleModuleInverseImage.{0,0} Λ i
local notation "D" => etaleModuleDirectImage.{0,0} Λ i
local notation "Q" => etaleModuleDirectImageOfInverseImage.{0,0} Λ i
local notation "u" => (Q).mapDerivedCategoryTransFromId (etaleModuleInverseImageAdj.{0,0} Λ i).unit

/-- The unit of restriction to a closed subscheme, derived from the actual
unit of the abelian adjunction. -/
def closedRestrictionUnit : 𝟭 (DerivedCategory.Plus (A)) ⟶ (Q).mapDerivedCategoryPlus where
  app M := ObjectProperty.homMk ((u).app M.obj)
  naturality M N f := by
    apply DerivedCategory.Plus.ι.map_injective
    exact (u).naturality f.hom

/-- The canonical unit is an isomorphism on every object supported on the
closed subscheme, as follows from the open–closed triangle. -/
theorem closedRestrictionUnit_isIso {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (compl : Set.range j.base = (Set.range i.base)ᶜ) (M : DerivedCategory.Plus (A))
    (van : IsZero ((etaleModuleDerivedInverseImagePlus.{0,0} Λ j).obj M)) :
    IsIso ((closedRestrictionUnit Λ i).app M) := by
  let T := etaleModuleRestriction.{0,0} Λ j
  let E := etaleModuleExtensionByZero.{0,0} Λ j
  let e := Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso (etaleModuleInverseImageRestrictionIso.{0,0} Λ j)
  have z := van.of_iso (e.app M).symm
  have z' := (DerivedCategory.Plus.ι ⋙ E.mapDerivedCategory).map_isZero z
  obtain ⟨δ,tri⟩ := exists_distTriang_etaleModuleExtensionByZero_directImage Λ i j compl M.obj
  have comp := (Stacks.DerivedFunctor.mapDerivedCategoryCompIso T E).app M.obj
  have : IsIso ((u).app M.obj) := (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ tri).mp (z'.of_iso comp.symm)
  have : IsIso (DerivedCategory.Plus.ι.map ((closedRestrictionUnit Λ i).app M)) := ‹IsIso ((u).app M.obj)›
  exact isIso_of_reflects_iso ((closedRestrictionUnit Λ i).app M) DerivedCategory.Plus.ι

variable {Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] (jf : CompactificationOf (Over.mk f))
local notation "R" => derivedLowerShriek.{0,0} f jf Λ
local notation "RZ" => derivedLowerShriek.{0,0} (i ≫ f) (jf.restrictClosed i) Λ

/-- Restriction under compact pushforward is a natural transformation on
all bounded-below complexes. -/
def compactClosedRestriction : (R) ⟶ (I).mapDerivedCategoryPlus ⋙ (RZ) :=
  Functor.whiskerRight (closedRestrictionUnit Λ i) (R) ≫
    (Functor.isoWhiskerRight (Stacks.DerivedFunctor.mapDerivedCategoryPlusCompIso (I) (D)).symm (R)).hom ≫
    (Functor.isoWhiskerLeft (I).mapDerivedCategoryPlus
      (Functor.isoWhiskerRight (D).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.symm (R) ≪≫
        (derivedLowerShriekRestrictClosedIso.{0,0} Λ jf i).symm)).hom

theorem compactClosedRestriction_isIso {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (compl : Set.range j.base = (Set.range i.base)ᶜ) (M : DerivedCategory.Plus (A))
    (van : IsZero ((etaleModuleDerivedInverseImagePlus.{0,0} Λ j).obj M)) :
    IsIso ((compactClosedRestriction Λ i f jf).app M) := by
  have := closedRestrictionUnit_isIso Λ i j compl M van
  dsimp only [compactClosedRestriction, NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

end DimensionGrowth.Fourier
