/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Exactness
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleGlobalSectionsUnit
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleBaseChangeMap
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstantConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ZModLocallyConstant
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafForgetAbelian

/-! The two variables of the mod-two Yoneda pairing on an open immersion. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{1}
local instance complementBinaryHasSheafify (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance complementBinaryHasExt (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _
local notation "Λ" => ZMod 2
local notation "line" X:arg => constantModuleSheaf (Λ) (Scheme.smallEtaleTopology X)
local notation "binary" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{1}).obj
  (AddCommGrpCat.of (ULift.{1} (ZMod 2)))
local notation "J" j:arg => etaleModuleExtensionByZero.{0,0} (Λ) j
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]

private def binaryForgetConstant (Y : Scheme.{0}) :
    (etaleModuleUnderlyingAbelian Y (Λ)).obj (line Y) ≅ binary Y :=
  (Stacks.ModuleCatLift.constantSheafForget₂Iso.{1} (Λ) Y.smallEtaleTopology).app
    (ModuleCat.of (Λ) (ULift.{1} (Λ)))

/-- Comparison with the same extension-by-zero cohomology at every cyclic precision. -/
def complementCompactCyclicExt (m t : ℕ) :
    Ext (constantModuleSheaf (ZMod m) X.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{0,0} (ZMod m) j).obj
        (constantModuleSheaf (ZMod m) U.smallEtaleTopology)) t ≃+
      Sheaf.H.{1} ((extensionByZero.{0,0} j).obj ((etaleRestriction.{0,0} j).obj
        ((constantSheaf X.smallEtaleTopology Ab).obj (AddCommGrpCat.of (ULift.{1} (ZMod m)))))) t := by
  let e := (asIso ((etaleModuleExtensionByZeroForget.{0,0} (ZMod m) j).app (constantModuleSheaf (ZMod m) U.smallEtaleTopology))).symm ≪≫
    (extensionByZero.{0,0} j).mapIso (((Stacks.ModuleCatLift.constantSheafForget₂Iso.{1} (ZMod m) U.smallEtaleTopology).app (ModuleCat.of (ZMod m) (ULift.{1} (ZMod m)))) ≪≫
      (etaleRestrictionConstantSheafIso j (AddCommGrpCat.of (ULift.{1} (ZMod m)))).symm)
  exact (extConstantAddEquivSheafH X _ t).trans
    (((Sheaf.functorH.{1} X.smallEtaleTopology t).mapIso e).addCommGroupIsoToAddEquiv)

/-- Compact mod-two classes are the left variable of the Yoneda pairing. -/
def complementCompactBinaryExt (t : ℕ) :
    Ext (line X) ((J j).obj (line U)) t ≃+
      Sheaf.H.{1} ((extensionByZero.{0,0} j).obj
        ((etaleRestriction.{0,0} j).obj (binary X))) t := complementCompactCyclicExt j 2 t

/-- Exact adjunction along the open immersion identifies the right variable
with ordinary cohomology of the open, including its actual coefficient sheaf. -/
def complementOrdinaryBinaryExt (t : ℕ) :
    Ext ((J j).obj (line U)) ((J j).obj (line U)) t ≃+
      Sheaf.H.{1} (binary U) t := by
  let adj := etaleModuleExtensionByZeroAdj.{0,0} (Λ) j
  let M := (J j).obj (line U)
  let e := asIso (adj.unit.app (line U))
  let right := AddEquiv.ofBijective (Stacks.ExtAdjunction.extMap adj (line U) M t)
    (Stacks.ExtAdjunction.extMap_bijective adj (line U) M t)
  let unit := AddEquiv.ofBijective ((Ext.mk₀ e.hom).postcomp (line U) (add_zero t))
    (Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso e.hom t)
  exact right.symm.trans (unit.symm.trans ((extConstantAddEquivSheafH U (line U) t).trans
    (((Sheaf.functorH.{1} U.smallEtaleTopology t).mapIso (binaryForgetConstant U)).addCommGroupIsoToAddEquiv)))

end DimensionGrowth.Marmon
