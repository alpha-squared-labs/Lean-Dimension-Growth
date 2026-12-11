/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactModuleExt
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksDerivedExtension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorSingleObject
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! On a chosen compactification over a field, the project's compact groups
compute the bounded below derived compact cohomology of Stacks, Tag 0GJZ. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius

namespace DimensionGrowth.EtaleSiteComparison

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (k : Type) [Field k] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f))

local instance : HasLimitsOfSize.{1,1} (ModuleCat.{1} R) :=
  ModuleCat.hasLimitsOfSize.{1,1,1,0}

private def globalSectionsDirectImage {S T : Scheme.{0}} (p : S ⟶ T) :
    etaleModuleDirectImage.{0,0} R p ⋙ etaleModuleGlobalSections.{0,0} R T ≅
      etaleModuleGlobalSections.{0,0} R S := by
  have terminal := IsTerminal.isTerminalObj (smallEtaleBaseChange p) _ (terminalIsTerminal (C := T.Etale))
  exact Functor.isoWhiskerLeft _ (Sheaf.ΓNatIsoSheafSections T.smallEtaleTopology
    (ModuleCat.{1} R) terminalIsTerminal) ≪≫
    (Sheaf.ΓNatIsoSheafSections S.smallEtaleTopology (ModuleCat.{1} R) terminal).symm

/-- Tag 0GJZ evaluated at a sheaf in degree zero computes the original
small-site compact cohomology. This applies in every degree, over any field. -/
def compactCohomologyDerivedEquiv (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    EtaleCompactSections.compactCohomology j.immersion F n ≃+
      ((compactlySupportedCohomologyGroup.{0,0} k f j R (n : ℤ)).obj
        ((DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X) 0).obj
          ((sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)).obj F))) := by
  let K := (sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)).obj F
  let E : Sheaf X.smallEtaleTopology (ModuleCat.{1} R) ⥤
      Sheaf j.space.smallEtaleTopology (ModuleCat.{1} R) :=
    etaleModuleExtensionByZero.{0,0} R j.immersion
  let G := etaleModuleGlobalSections.{0,0} R j.space
  let U := forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}
  have : E.Additive := etaleModuleExtensionByZero_additive.{0,0} R j.immersion
  have : E.PreservesHomology := stacksModuleExtensionPreservesHomology j.immersion R
  have : PreservesFiniteLimits E := Functor.preservesFiniteLimits_of_preservesHomology
    (C := Sheaf X.smallEtaleTopology (ModuleCat.{1} R))
    (D := Sheaf j.space.smallEtaleTopology (ModuleCat.{1} R)) E
  have : PreservesFiniteColimits E := Functor.preservesFiniteColimits_of_preservesHomology
    (C := Sheaf X.smallEtaleTopology (ModuleCat.{1} R))
    (D := Sheaf j.space.smallEtaleTopology (ModuleCat.{1} R)) E
  let single := E.rightDerivedFunctorPlusObjSingleIso K
  let leray := (rightDerivedFunctorPlusCompIsoOfIso (etaleModuleDirectImage.{0,0} R j.toBase)
    (etaleModuleGlobalSections.{0,0} R (Spec (.of k))) G (globalSectionsDirectImage R j.toBase)).symm
  let e := U.mapIso ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) n).mapIso
      ((etaleModuleDerivedGlobalSections.{0,0} R (Spec (.of k))).mapIso
        ((etaleModuleDerivedDirectImage.{0,0} R j.toBase).mapIso single) ≪≫ leray.app _)) ≪≫
    U.mapIso ((Stacks.DerivedIndexing.rightDerivedIso G n).app (E.obj K)).symm ≪≫
    ((extConstantModuleSheafIsoRightDerived R j.space.smallEtaleTopology n).app (E.obj K)).symm
  exact (compactCohomologyModuleExt j.immersion R F n).trans e.symm.addCommGroupIsoToAddEquiv

end DimensionGrowth.EtaleSiteComparison
