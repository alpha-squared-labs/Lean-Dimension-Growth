/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationGysin
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsDerived
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactPlusHomologyComposition
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatIso

/-! Restricting scalars commutes with the specialized complement complex,
including its open direct image, proper direct image and global sections. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
  {U X Y : Scheme.{0}} (b : U ⟶ X) [IsOpenImmersion b]
  {K : Type} [Field K] (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (g : Spec (.of K) ⟶ Y)
local notation "rs" X:arg => etaleModuleRestrictScalars φ X
local notation "DR" X:arg => (rs X).mapDerivedCategoryPlus
local notation "P" R:arg => etaleModuleInverseImage.{0,0} R g
local notation "E" R:arg => etaleModuleExtensionByZero.{0,0} R j.immersion
local notation "D" R:arg h:arg => etaleModuleDerivedDirectImage.{0,0} R h
local notation "J" => j.immersion
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q
local notation "S₀" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)

/-- The derived open direct image has its coefficients on the genuine open
complement. The parameter pullback occurs after compact pushforward. -/
abbrev parameterComplementFunctor (R : Type) [CommRing R] :=
  (D R b) ⋙ parameterCompactComplex R f j g

def parameterComplementScalarIso (M : DerivedCategory.Plus (EtaleModules.{0,0} S U)) :
    (ModuleCat.restrictScalars.{1} φ).mapDerivedCategoryPlus.obj ((parameterComplementFunctor b f j g S).obj M) ≅
      (parameterComplementFunctor b f j g R).obj ((DR U).obj M) := by
  let Q := Spec (.of K)
  let G := etaleModuleDerivedGlobalSections.{0,0} R Q
  let ie := (mapDerivedCategoryPlusCompIso (P S) (rs Q)) ≪≫
    mapDerivedCategoryPlusNatIso (etaleModuleInverseImageRestrictScalars φ g).symm ≪≫
    (mapDerivedCategoryPlusCompIso (rs Y) (P R)).symm
  let ee := (mapDerivedCategoryPlusCompIso (E S) (rs j.space)) ≪≫
    mapDerivedCategoryPlusNatIso (etaleModuleExtensionByZeroRestrictScalars φ (J)).symm ≪≫
    (mapDerivedCategoryPlusCompIso (rs X) (E R)).symm
  let ext := Functor.isoWhiskerRight (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus (E S)) _ ≪≫ ee ≪≫
    Functor.isoWhiskerLeft _ (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus (E R)).symm
  let L := (G)
  let L₁ := (P R).mapDerivedCategoryPlus ⋙ L
  let L₂ := (D R j.toBase) ⋙ L₁
  let L₃ := (E R).rightDerivedFunctorPlus ⋙ L₂
  exact (etaleModuleDerivedGlobalSectionsRestrictScalars φ Q).app _ ≪≫ L.mapIso (ie.app _) ≪≫
    L₁.mapIso ((etaleModuleDerivedDirectImageRestrictScalars φ j.toBase).app _) ≪≫
    L₂.mapIso (ext.app _) ≪≫ L₃.mapIso ((etaleModuleDerivedDirectImageRestrictScalars φ b).app M)

def parameterComplementSingleScalarIso (M : EtaleModules.{0,0} S U) (q : ℤ) :
    (ModuleCat.restrictScalars.{1} φ).obj ((H q).obj ((parameterComplementFunctor b f j g S).obj ((S₀).obj M))) ≅
      (H q).obj ((parameterComplementFunctor b f j g R).obj ((S₀).obj ((rs U).obj M))) :=
  by
  let e : (DR U).obj ((S₀).obj M) ≅ (S₀).obj ((rs U).obj M) :=
    DerivedCategory.Plus.ι.preimageIso (((rs U).mapDerivedCategorySingleFunctor 0).app M)
  exact (((ModuleCat.restrictScalars.{1} φ).mapDerivedCategoryHomologyIso q).app
    ((parameterComplementFunctor b f j g S).obj ((S₀).obj M)).obj).symm ≪≫
  (H q).mapIso (parameterComplementScalarIso φ b f j g ((S₀).obj M) ≪≫
    (parameterComplementFunctor b f j g R).mapIso e)

end DimensionGrowth.BettiPhaseGraph.GenericFlag
