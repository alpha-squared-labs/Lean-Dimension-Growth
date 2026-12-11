/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityModuleCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.RootsOfUnityFirstCohomology
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceCocycle
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE

/-! The first étale group of projective space from Kummer and its Picard group. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
/-- The first finite constant group of projective space vanishes.
Kummer identifies it with torsion in its infinite cyclic Picard group. -/
theorem projectiveSpace_firstConstantExt {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (N : ℕ) (pos : 0 < N) :
    let X := AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K)
    let L := constantModuleSheaf (ZMod 2) X.smallEtaleTopology
    Subsingleton (Ext L L 1) := by
  let X := AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K)
  let f := Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K N
  have : IsProper f := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K N
  have : IsIntegral X := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj K N
  let : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) := by
    have := Sheaf.locallySmall_of_small.{1,1,0,1,2} X.smallEtaleTopology AddCommGrpCat.{1}
    have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} X.smallEtaleTopology AddCommGrpCat.{1}
    exact hasExt_of_enoughInjectives.{1} _
  have odd : ringChar K ≠ 2 := by
    intro h
    have := CharP.cast_eq_zero K (ringChar K)
    rw [h] at this
    exact (NeZero.ne (2 : K)) (by exact_mod_cast this)
  let e := Stacks.Kummer.extConstantAddEquivSheafHRootsOfUnity f (IsPrimitiveRoot.neg_one (ringChar K) odd)
    (by decide : (2 : ℕ) ≠ 0) 1
  let tors := Stacks.Kummer.h1RootsOfUnityAddEquivPicardTorsion.{1,0,0} X 2 (by decide)
    (Stacks.Kummer.isUnit_natCast_globalSections X 2 f (isUnit_iff_ne_zero.mpr (NeZero.ne _)))
    (Stacks.Kummer.surjective_sheafH_map_powMap_zero X (n := 2)
      (Stacks.Kummer.exists_pow_eq_globalUnit X 2 f (by decide)))
  let pic : ℤ ≃+ Stacks.Picard.ofScheme X := Stacks.PicardUFD.twistPicardAddEquiv K N pos
  have : Subsingleton (AddSubgroup.torsionBy (Stacks.Picard.ofScheme X) (2 : ℤ)) := by
    apply subsingleton_of_forall_eq 0
    intro a
    apply Subtype.ext
    apply pic.symm.injective
    have ha : (2 : ℕ) • a.val = 0 := (AddSubgroup.torsionBy.nsmul_iff.mp a.property)
    have hz := congrArg pic.symm ha
    rw [map_nsmul, map_zero, two_nsmul] at hz
    change pic.symm a.val = pic.symm 0
    rw [map_zero]
    omega
  exact (e.trans tors).injective.subsingleton
end DimensionGrowth.Marmon
