/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleHomDevissage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ConstructibleCurveCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleGlobalSectionsUnit
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-! Reduction of finite Ext between constructible sheaves to ordinary
cohomology on affine étale objects, by finite shriek presentations. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleExtensionByZero_preservesFiniteLimits etaleModuleRestriction_preservesFiniteLimits
  etaleModuleRestriction_preservesFiniteColimits Abelian.hasFiniteBiproducts
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

universe w

private theorem finiteExt_of_presentations {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    (P : ObjectProperty C) (G : C) (cover : ∀ F : C, P F → ∃ (V : C) (p : V ⟶ F), Epi p ∧
      P (kernel p) ∧ ∀ q : ℕ, Finite (Ext.{w} V G q)) (F : C) (hF : P F) (q : ℕ) :
    Finite (Ext.{w} F G q) := by
  induction q generalizing F with
  | zero =>
    obtain ⟨V,p,epi,_,finite⟩ := cover F hF
    have := finite 0
    exact Finite.of_injective _ (Ext.precomp_mk₀_injective_of_epi.{w} G p)
  | succ q ih =>
    obtain ⟨V,p,epi,ker,finite⟩ := cover F hF
    let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have ex : S.ShortExact := ⟨ShortComplex.exact_kernel _⟩
    have : Finite (Ext.{w} S.X₁ G q) := ih _ ker
    have : Finite (Ext.{w} S.X₂ G (q+1)) := finite _
    exact (Ext.contravariant_sequence_exact₃' ex G q (q+1) (by omega)).ab_finite

variable (A : Type) [CommRing A]

/-- Ext out of one affine étale shriek generator is ordinary cohomology
of the restriction. The identification itself holds for every étale map. -/
def shriekGeneratorExtCohomologyEquiv {X U : Scheme.{0}} (j : U ⟶ X) [Etale j]
    (G : EtaleModules.{0,0} A X) (q : ℕ) :
    Ext.{1} ((etaleModuleShriekConstant.{0,0} A j).obj (ModuleCat.of A (ULift.{1} A))) G q ≃+
      (((etaleModuleGlobalSections.{0,0} A U).rightDerived q).obj ((etaleModuleRestriction.{0,0} A j).obj G)) := by
  let M := constantModuleSheaf A U.smallEtaleTopology
  let adj := etaleModuleExtensionByZeroAdj.{0,0} A j
  have := adj.isLeftAdjoint
  exact (adj.extEquiv.{1,1} (X := M) (Y := G) (n := q)).trans
    (((extConstantModuleSheafIsoRightDerived A U.smallEtaleTopology q).app
      ((etaleModuleRestriction.{0,0} A j).obj G)).addCommGroupIsoToAddEquiv)

/-- If every affine étale chart has finite ordinary cohomology for
constructible modules, then all Ext groups between constructible sheaves
on the ambient quasi-compact quasi-separated scheme are finite. -/
theorem finiteExt_constructible_of_affineEtaleCohomology [IsNoetherianRing A]
    (X : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X]
    (localFinite : ∀ {U : Scheme.{0}} (j : U ⟶ X) [Etale j] [IsAffine U]
      (M : EtaleModules.{0,0} A U), IsConstructibleEtaleModule A M → ∀ q : ℕ,
        Finite (((etaleModuleGlobalSections.{0,0} A U).rightDerived q).obj M))
    (F G : EtaleModules.{0,0} A X) (cf : IsConstructibleEtaleModule A F) (cg : IsConstructibleEtaleModule A G)
    (q : ℕ) : Finite (Ext.{1} F G q) := by
  classical
  let B := BigEtaleSite.containing X
  let Z := B.obj X (BigEtaleSite.contains_containing X)
  let P := IsBigSiteConstructibleEtaleModule B Z A
  have : CompactSpace Z.obj := inferInstanceAs (CompactSpace X)
  have : QuasiSeparatedSpace Z.obj := inferInstanceAs (QuasiSeparatedSpace X)
  have := isWeakSerreClass_isBigSiteConstructibleEtaleModule B Z A
  have : P.IsClosedUnderFiniteCoproducts := isClosedUnderFiniteCoproducts_isConstructibleEtaleModule B Z A
  apply finiteExt_of_presentations P G _ F
    ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf A B Z.property F).mp cf) q
  intro N nc
  obtain ⟨d,U,aff,p,epi⟩ := exists_epi_sigma_smallEtaleShriekGenerator B Z A N nc
  let V i := smallEtaleShriekGenerator B Z A (U i)
  have cons (i : Fin d) : P (V i) := by
    have := aff i
    exact isConstructibleEtaleModule_etaleModuleShriekConstant B Z A (U i)
  refine ⟨_,p,epi,P.prop_kernel p (P.prop_coproduct cons) nc,?_⟩
  intro n
  have pieces (i : Fin d) : Finite (Ext.{1} (V i) G n) := by
    let j := B.inclusion.map (U i).obj.hom
    have : Etale j := (U i).property
    have : IsAffine (B.inclusion.obj (U i).obj.left) := aff i
    let M := (etaleModuleRestriction.{0,0} A j).obj G
    have : Finite (((etaleModuleGlobalSections.{0,0} A _).rightDerived n).obj M) :=
      localFinite j M (isConstructibleEtaleModule_etaleModuleRestriction A j G cg) n
    exact Finite.of_equiv _ (shriekGeneratorExtCohomologyEquiv A j G n).symm.toEquiv
  have : Finite (Ext.{1} (⨁ V) G n) :=
    Finite.of_equiv _ (Ext.biproductAddEquiv.{1} (biproduct.isBilimit V) G n).symm.toEquiv
  exact Finite.of_equiv (Ext.{1} (⨁ V) G n)
    ((((extFunctor.{1} n).mapIso (biproduct.isoCoproduct V).op).app G).symm.addCommGroupIsoToAddEquiv.toEquiv)

/-- On affine space over a field, ordinary cohomological finiteness on
separated finite-type schemes supplies every affine étale generator test. -/
theorem hasFiniteConstructibleExt_of_finiteTypeCohomology [IsNoetherianRing A]
    (k : Type) [Field k] (m : ℕ)
    (finite : ∀ {U : Scheme.{0}} (p : U ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
      (M : EtaleModules.{0,0} A U), IsConstructibleEtaleModule A M → ∀ q : ℕ,
        Finite (((etaleModuleGlobalSections.{0,0} A U).rightDerived q).obj M)) :
    HasFiniteConstructibleExt k m A := by
  let V := Spec (.of (MvPolynomial (Fin m) k))
  let π := fourierVectorBase k m
  have : LocallyOfFiniteType π := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  refine finiteExt_constructible_of_affineEtaleCohomology A V ?_
  intro U j et aff M cm q
  have : IsAffineHom (j ≫ π) := isAffineHom_of_isAffine _
  have : IsSeparated (j ≫ π) := IsSeparated.of_isAffineHom _
  exact finite (j ≫ π) M cm q

end DimensionGrowth.Fourier
