/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveMiddleCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafForgetAbelian
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE

/-! At a proper fibre the geometric compact-support complex of a
constant module in degree zero computes ordinary étale cohomology. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
local notation "Ab" => AddCommGrpCat.{1}
local instance (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f]
local notation "Y" => fieldBaseChange (Over.mk f) K
local notation "j" => CompactificationOf.ofProper f

/-- The finite-level geometric group on a proper scheme with constant
coefficients, for any commutative coefficient ring and every degree. -/
@[no_expose] def properConstantCompactCohomology (R : Type) [CommRing R] (i : ℕ) :
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) (i : ℤ)).obj
      ((compactSupportFrobeniusFunctor.{0,0} R f (j) K).obj
        ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj
          (Stacks.Cohomology.GlobalSections.constantModuleSheaf R X.smallEtaleTopology)))) ≃+
      Sheaf.H.{1} ((constantSheaf (Y).smallEtaleTopology Ab).obj (AddCommGrpCat.of (ULift.{1} R))) i := by
  let C := Stacks.Cohomology.GlobalSections.constantModuleSheaf R X.smallEtaleTopology
  let a := fieldBaseChangeProj (Over.mk f) K
  let M := (etaleModuleInverseImage.{0,0} R a).obj C
  let e := (etaleModuleUnderlyingAbelian (Y) R).mapIso
      ((etaleModuleInverseImageConstantIso.{0,0} R a).app (ModuleCat.of R (ULift.{1} R))) ≪≫
    (Stacks.ModuleCatLift.constantSheafForget₂Iso.{1} R (Y).smallEtaleTopology).app (ModuleCat.of R (ULift.{1} R))
  exact (extConstantAddEquivCompactSupportCohomology R f K C i).trans
    ((extConstantAddEquivSheafH (Y) M i).trans ((Sheaf.functorH.{1} (Y).smallEtaleTopology i).mapIso e).addCommGroupIsoToAddEquiv)

end DimensionGrowth.Marmon
