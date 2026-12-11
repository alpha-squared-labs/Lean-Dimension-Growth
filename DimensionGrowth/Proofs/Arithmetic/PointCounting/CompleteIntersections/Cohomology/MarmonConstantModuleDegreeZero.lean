/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonDegreeZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CupProductRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsCohomology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafForgetAbelian
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE

/-! Pullback on the zeroth étale cohomology of a cyclic constant module
sheaf on an irreducible scheme. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.Cohomology.GlobalSections Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v

/-- In a cyclic additive endomorphism ring, an additive map fixing the identity fixes every morphism. -/
private theorem cyclicEnd_fixed {D : Type u} [Category.{v} D] [Preadditive D] (A : D)
    (N : ℕ) [NeZero N] (e : (A ⟶ A) ≃+ ZMod N) (f : (A ⟶ A) →+ (A ⟶ A))
    (fixed : f (𝟙 A) = 𝟙 A) (y : A ⟶ A) : f y = y := by
  let a := e.symm 1
  have mult (x : A ⟶ A) : (e x).val • a = x := by
    apply e.injective
    rw [map_nsmul, e.apply_symm_apply, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  let m := (e (f a)).val
  have scalar (x : A ⟶ A) : f x = m • x := by
    conv_lhs => rw [← mult x, map_nsmul, ← mult (f a)]
    exact (smul_comm _ m a).trans (congrArg (m • ·) (mult x))
  have unit : m • 𝟙 A = 𝟙 A := (scalar _).symm.trans fixed
  calc f y = m • y := scalar y
       _ = (m • 𝟙 A) ≫ y := by rw [Preadditive.nsmul_comp, Category.id_comp]
       _ = y := by rw [unit, Category.id_comp]

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
local notation "Ab" => AddCommGrpCat.{1}
local instance cyclicModuleDegreeZeroSheafify (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance cyclicModuleDegreeZeroHasExt (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _
variable (X : Scheme.{0}) [IrreducibleSpace X] (N : ℕ) [NeZero N]
local notation "R" => ZMod N
local notation "C" => constantModuleSheaf.{0} (R) X.smallEtaleTopology

private theorem constantExtZero_fixed (g : Ext.{1} (C) (C) 0 →+ Ext.{1} (C) (C) 0)
    (fixed : g (Ext.mk₀ (𝟙 _)) = Ext.mk₀ (𝟙 _)) (x : Ext.{1} (C) (C) 0) : g x = x := by
  let iso := (Stacks.ModuleCatLift.constantSheafForget₂Iso.{1} (R) X.smallEtaleTopology).app
    (ModuleCat.of (R) (ULift.{1} (R)))
  let E : Ext.{1} (C) (C) 0 ≃+ (R) := (extConstantAddEquivSheafH X (C) 0).trans
    (((Sheaf.functorH.{1} X.smallEtaleTopology 0).mapIso iso).addCommGroupIsoToAddEquiv.trans
      (constantH0Equiv X (R)))
  let h : Ext.{1} (C) (C) 0 ≃+ ((C) ⟶ (C)) := Ext.addEquiv₀
  let f := h.toAddMonoidHom.comp (g.comp h.symm.toAddMonoidHom)
  have hu : f (𝟙 (C)) = 𝟙 (C) := by
    change h (g (Ext.mk₀ (𝟙 (C)))) = 𝟙 (C)
    rw [fixed]
    exact h.apply_symm_apply _
  have hfix := cyclicEnd_fixed (C) N (h.symm.trans E) f hu (h x)
  apply h.injective
  change h (g (h.symm (h x))) = h x at hfix
  rwa [h.symm_apply_apply] at hfix

/-- Pullback along an endomorphism fixes the degree-zero classes of the
constant cyclic module sheaf on an irreducible scheme. -/
theorem constantModuleDegreeZero_selfMap (φ : X ⟶ X) (x : Ext.{1} (C) (C) 0) :
    constantExtRestriction (R) φ 0 x = x := by
  refine constantExtZero_fixed X N (constantExtRestriction (R) φ 0) ?_ x
  rw [constantExtRestriction_apply, Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id,
    Ext.mk₀_comp_mk₀, Category.comp_id, Ext.mk₀_comp_mk₀, Iso.hom_inv_id]

end DimensionGrowth.Marmon
