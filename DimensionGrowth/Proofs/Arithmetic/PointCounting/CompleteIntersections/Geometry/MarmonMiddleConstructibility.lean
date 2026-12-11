/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonUniversalCompleteIntersection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactIdentityComparison
import Mathlib.Logic.Small.Set

/-! The integral parameter scheme and all projective total spaces of
the prescribed degrees lie in one big étale site. The source of the
proper direct image is the constructible torsion constant binary sheaf.
The trivial compactification identifies its lower shriek with the
classically indexed direct image used for the middle Betti bound. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra moduleCat_hasLimitsOfSize HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n r b : ℕ}
local notation "A" => ParameterRing n r b
local notation "S" => Spec (.of (A))
local notation "Λ" => ZMod 2

abbrev universalProjection (ds : Fin r → Fin (b+1)) :=
  projectiveProjection (A) (universalForms ds) (fun i ↦ (ds i).val) (fun _ ↦ homogeneousComponent_mem ..)

abbrev universalTotal (ds : Fin r → Fin (b+1)) : Scheme.{0} :=
  (Arrow.mk (universalProjection (n := n) ds)).left

def familySite (n r b : ℕ) : BigEtaleSite.{0} :=
  BigEtaleSite.ofSet (insert (Spec (.of (ParameterRing n r b))) (Set.range (universalTotal (n := n) (r := r) (b := b))))

theorem familySite_contains_base : (familySite n r b).Contains (S) :=
  BigEtaleSite.contains_ofSet _ (Set.mem_insert _ _)

theorem familySite_contains_total (ds : Fin r → Fin (b+1)) :
    (familySite n r b).Contains (universalTotal (n := n) ds) :=
  BigEtaleSite.contains_ofSet _ (Set.mem_insert_of_mem _ (Set.mem_range_self ds))

local notation "B" => familySite n r b
local notation "base" => (B).obj (S) familySite_contains_base

abbrev universalConstant (ds : Fin r → Fin (b+1)) : EtaleModules.{0,0} Λ (universalTotal (n := n) ds) :=
  (constantSheaf _ (ModuleCat.{1} Λ)).obj (ModuleCat.of Λ (ULift.{1} Λ))

/-- The constant sheaf on each entire total space, including singular
and characteristic-two fibres, is constructible and torsion. -/
theorem universalConstant_constructible_torsion (ds : Fin r → Fin (b+1)) :
    IsBigSiteConstructibleEtaleModule (B) ((B).obj _ (familySite_contains_total ds)) Λ (universalConstant ds) ∧
      IsTorsionEtaleModule Λ _ (universalConstant (n := n) ds) := by
  let f := universalProjection (n := n) ds
  have : IsProper f := projectiveProjection_proper ..
  let X := (B).obj _ (familySite_contains_total ds)
  have : CompactSpace X.obj := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X.obj := quasiSeparatedSpace_of_quasiSeparated f
  refine ⟨isConstructibleEtaleModule_constantSheaf_of_finite (B) X Λ _ ?_,
    isTorsionEtaleModule_of_natCast_eq_zero Λ 2 (by decide) (by decide) _⟩
  exact Module.Finite.equiv (ULift.moduleEquiv.symm : Λ ≃ₗ[Λ] ULift.{1} Λ)

/-- Ordinary higher direct image on the universal coefficient space. -/
def middleDirectImage (ds : Fin r → Fin (b+1)) : EtaleModules.{0,0} Λ (S) :=
  ((etaleModuleDirectImage.{0,0} Λ (universalProjection ds)).rightDerived (n-r-1)).obj (universalConstant ds)

def MiddleConstructible (ds : Fin r → Fin (b+1)) : Prop :=
  IsBigSiteConstructibleEtaleModule (B) (base) Λ (middleDirectImage ds)

/-- The proper compactification identifies the ordinary direct image
in each degree with the corresponding cohomology of the lower shriek. -/
theorem directImageConstructible_iff_lowerShriek (ds : Fin r → Fin (b+1)) (i : ℕ) :
    IsBigSiteConstructibleEtaleModule (B) (base) Λ
      (((etaleModuleDirectImage.{0,0} Λ (universalProjection ds)).rightDerived i).obj (universalConstant ds)) ↔
      IsBigSiteConstructibleEtaleModule (B) (base) Λ
      ((DerivedCategory.Plus.homologyFunctor _ (i : ℤ)).obj
        ((derivedLowerShriek.{0,0} (universalProjection ds) (CompactificationOf.ofProper _) Λ).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (universalConstant ds)))) := by
  let f := universalProjection (n := n) ds
  let T := universalConstant (n := n) ds
  let e : derivedLowerShriek.{0,0} f (CompactificationOf.ofProper f) Λ ≅ etaleModuleDerivedDirectImage Λ f :=
    Functor.isoWhiskerRight
      (Functor.rightDerivedFunctorPlusIdIsoOf _ (etaleModuleExtensionByZeroIdIso.{0,0} Λ _)) _ ≪≫ Functor.leftUnitor _
  let derived := (DerivedCategory.Plus.homologyFunctor _ (i : ℤ)).mapIso
    (e.app ((DerivedCategory.Plus.singleFunctor _ 0).obj T))
  let indexed := (Stacks.DerivedIndexing.rightDerivedIso (etaleModuleDirectImage.{0,0} Λ f) i).app T
  have := isWeakSerreClass_isBigSiteConstructibleEtaleModule (B) (base) Λ
  exact (IsBigSiteConstructibleEtaleModule (B) (base) Λ).prop_iff_of_iso (indexed ≪≫ derived.symm)

/-- Constructibility in the middle degree of the universal family. -/
theorem middleConstructible_iff_lowerShriek (ds : Fin r → Fin (b+1)) :
    MiddleConstructible (n := n) ds ↔ IsBigSiteConstructibleEtaleModule (B) (base) Λ
      ((DerivedCategory.Plus.homologyFunctor _ (n-r-1 : ℕ)).obj
        ((derivedLowerShriek.{0,0} (universalProjection ds) (CompactificationOf.ofProper _) Λ).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (universalConstant ds)))) :=
  directImageConstructible_iff_lowerShriek ds (n-r-1)

end DimensionGrowth.Marmon
