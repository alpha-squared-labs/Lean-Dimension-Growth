/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksExtensionByZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Exactness
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorBoundedBelow

/-! The project extension by zero on complexes of small modules computes
the bounded-below derived extension by zero of Stacks after lifting the
coefficient universe. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (R : Type) [CommRing R]
local notation "M₁" => ModuleCat.{1} R
local notation "Ab" => AddCommGrpCat.{1}
local notation "V" => forget₂ (ModuleCat.{1} R) Ab
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology
local notation "E₁" => etaleModuleExtensionByZero.{0,0} R j
local notation "E₀" => EtaleCompactSections.extensionByZero j R
local notation "L" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (ModuleCat.uliftFunctor.{1,0} R)

local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance : (V).IsLeftAdjoint := inferInstanceAs
  ((ModuleCat.restrictScalars.{1} (Int.castRingHom R) ⋙ forget₂ (ModuleCat.{1} ℤ) Ab).IsLeftAdjoint)
local instance : (V).IsRightAdjoint := inferInstanceAs
  ((ModuleCat.restrictScalars.{1} (Int.castRingHom R) ⋙ forget₂ (ModuleCat.{1} ℤ) Ab).IsRightAdjoint)

/-- Exactness of extension by zero on the upper module sheaves follows
from Stacks 03S5 on their underlying abelian sheaves. -/
theorem stacksModuleExtensionPreservesHomology : (E₁).PreservesHomology := by
  let h := (openSite j).sheafPullbackConstructionSheafComposeMate M₁ (JX) (JY) (V)
  let e : sheafCompose (JX) (V) ⋙ Stacks.EtaleCohomology.extensionByZero.{0,0} j ≅
      (E₁) ⋙ sheafCompose (JY) (V) := asIso h
  have : PreservesFiniteLimits (Stacks.EtaleCohomology.extensionByZero.{0,0} j) :=
    Stacks.EtaleCohomology.extensionByZero_preservesFiniteLimits.{0,0} j
  have : HasLimitsOfSize.{0,0} M₁ := hasLimitsOfSizeOfUnivLE _
  have : HasLimitsOfSize.{0,0} (Sheaf (JY) M₁) := Sheaf.hasLimitsOfSize
  have : HasFiniteLimits (Sheaf (JY) M₁) := hasFiniteLimits_of_hasLimitsOfSize₀ _
  have : PreservesFiniteLimits (sheafCompose (JY) (V)) := inferInstance
  have : ReflectsFiniteLimits (sheafCompose (JY) (V)) := reflectsFiniteLimits_of_reflectsIsomorphisms _
  have : PreservesFiniteLimits ((E₁) ⋙ sheafCompose (JY) (V)) := preservesFiniteLimits_of_natIso e
  have : PreservesFiniteLimits (E₁) := preservesFiniteLimits_of_reflects_of_preserves (E₁) (sheafCompose (JY) (V))
  have : (E₁).IsLeftAdjoint := (etaleModuleExtensionByZeroAdj.{0,0} R j).isLeftAdjoint
  exact Functor.preservesHomologyOfExact (E₁)

local instance (S : Scheme.{0}) : (L S).Additive where map_add := by intros; rfl
local instance : (E₀).Additive := (EtaleCompactSections.extensionByZeroAdjunction j).left_adjoint_additive

/-- The degreewise comparison intertwines all maps of bounded-below
complexes before passage to the derived category. -/
def coefficientLiftExtensionComplexIso :
    ((E₀) ⋙ (L Y)).mapCochainComplexPlus ≅ (L X).mapCochainComplexPlus ⋙ (E₁).mapCochainComplexPlus := by
  let e := (Functor.mapHomologicalComplexCompIso
    (coefficientLiftStacksModuleExtensionByZero j R) (ComplexShape.up ℤ)).symm
  refine NatIso.ofComponents (fun C ↦ ObjectProperty.isoMk _ (e.app C.obj)) ?_
  intro C D f
  apply (CochainComplex.Plus.ι _).map_injective
  exact e.hom.naturality f.hom

/-- After passing to the derived category the same natural transformation
identifies the degreewise project construction with the Stacks derived
extension. In particular it intertwines endomorphisms of complexes. -/
def coefficientLiftStacksDerivedExtensionIso :
    ((E₀) ⋙ (L Y)).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      (L X).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙ etaleModuleDerivedExtensionByZero.{0,0} R j := by
  have : (E₁).PreservesHomology := stacksModuleExtensionPreservesHomology j R
  have : IsIso (E₁).rightDerivedFunctorPlusUnith :=
    Functor.isIso_rightDerivedFunctorPlusUnit_of_preservesHomology _
  let unit : (E₁).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ (E₁).rightDerivedFunctorPlus :=
    Functor.isoWhiskerLeft _ (DerivedCategory.Plus.quotientCompQhIso _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (E₁).quotientCompMapHomotopyCategoryPlusIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (asIso (E₁).rightDerivedFunctorPlusUnith) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (DerivedCategory.Plus.quotientCompQhIso _) _
  exact Functor.isoWhiskerRight (coefficientLiftExtensionComplexIso j R) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ unit

/-- For every bounded-below complex of small module sheaves the lifted
degreewise project construction represents the Stacks derived extension
by zero of the lifted complex. -/
def coefficientLiftStacksDerivedExtensionByZero (C : CochainComplex.Plus (Sheaf (JX) (ModuleCat.{0} R))) :
    DerivedCategory.Plus.Q.obj (((E₀) ⋙ (L Y)).mapCochainComplexPlus.obj C) ≅
      (etaleModuleDerivedExtensionByZero.{0,0} R j).obj
        (DerivedCategory.Plus.Q.obj ((L X).mapCochainComplexPlus.obj C)) :=
  (coefficientLiftStacksDerivedExtensionIso j R).app C

end DimensionGrowth.EtaleSiteComparison
