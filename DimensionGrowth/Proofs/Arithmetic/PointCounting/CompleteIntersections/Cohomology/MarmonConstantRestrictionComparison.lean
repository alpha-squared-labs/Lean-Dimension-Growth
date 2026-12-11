/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonOpenBinaryPairing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CupProductRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianPairRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RestrictionLongExactSequence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafForgetAbelian

/-! Restriction of the finite constant Yoneda groups in the Frobenius tower,
compared with restriction of the abelian sheaves used in localization. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard
local notation "Ab" => AddCommGrpCat.{1}
attribute [local instance] complementBinaryHasSheafify complementBinaryHasExt
local notation "line" m:arg X:arg => constantModuleSheaf (ZMod m) (Scheme.smallEtaleTopology X)
local notation "abline" m:arg X:arg => (constantSheaf (Scheme.smallEtaleTopology X) Ab).obj
  (AddCommGrpCat.of (ULift.{1} (ZMod m)))

/-- The two actual restriction maps are conjugate by additive equivalences,
for any morphism of schemes and any cyclic coefficient ring. -/
theorem finiteConstantRestrictionSquare {X Y : Scheme.{0}} (g : Y ⟶ X) (m i : ℕ) :
    ∃ (s : Ext (line m X) (line m X) i ≃+ Sheaf.H.{1} (abline m X) i)
      (t : Ext (line m Y) (line m Y) i ≃+
        Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} g).obj (abline m X)) i),
      ∀ x, t (constantExtRestriction (ZMod m) g i x) =
        etaleCohomologyRestrictionMap.{0,0,1} g (abline m X) i (s x) := by
  let L := ZMod m
  let G := etaleAbelianInverseImage.{0,0} g
  let e : (etaleModuleUnderlyingAbelian X L).obj (line m X) ≅ abline m X :=
    (Stacks.ModuleCatLift.constantSheafForget₂Iso.{1} L X.smallEtaleTopology).app
      (ModuleCat.of L (ULift.{1} L))
  let d := (etaleModuleUnderlyingAbelianInverseImageIso L g).app (line m X)
  let c := (etaleModuleUnderlyingAbelian Y L).mapIso (constantInverseImageIso L g).symm
  let v := c.symm ≪≫ d.symm ≪≫ G.mapIso e
  refine ⟨(extForgetSheafHAddEquiv L X _ i).trans
      (((Sheaf.functorH.{1} X.smallEtaleTopology i).mapIso e).addCommGroupIsoToAddEquiv),
    (extForgetSheafHAddEquiv L Y _ i).trans
      (((Sheaf.functorH.{1} Y.smallEtaleTopology i).mapIso v).addCommGroupIsoToAddEquiv), ?_⟩
  intro x
  change (extForgetSheafH L Y _ i (constantExtRestriction L g i x)).comp (Ext.mk₀ v.hom) (add_zero i) =
    etaleCohomologyRestrictionMap g _ i ((extForgetSheafH L X _ i x).comp (Ext.mk₀ e.hom) (add_zero i))
  rw [constantExtRestriction_eq, extForgetSheafH_comp_mk₀, extForgetSheafH_etaleModuleExtRestriction,
    etaleCohomologyRestrictionMap_comp_mk₀]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  simp [v, c, d, G, L, Category.assoc, Iso.hom_inv_id_app_assoc]

end DimensionGrowth.Marmon
