/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteCoefficientRestriction
public import StacksFrontier.Homology.ExtendScalars.Flat
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.HigherDirectImageExtendScalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionUnboundedSource
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveTopCompactSupportNoConstantQuotient

/-! Flat extension and restriction of finite coefficients on the bounded
constructible category of affine space. Their adjunction identifies the
two support estimates needed for restriction to preserve perversity. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
local notation "ind" X:arg => etaleModuleExtendScalars ρ X
local notation "res" X:arg => etaleModuleRestrictScalars ρ X

/-- Flatness makes extension of étale module coefficients left exact. -/
theorem flatEtaleExtendScalars_preservesFiniteLimits (flat : ρ.Flat) (X : Scheme.{0}) : PreservesFiniteLimits (ind X) := by
  let E := ModuleCat.extendScalars.{0,0,1} ρ
  have : PreservesFiniteLimits E := extendScalars_preservesFiniteLimits_of_flat' ρ flat
  change PreservesFiniteLimits (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj E ⋙ presheafToSheaf _ _)
  infer_instance

/-- Extension of finite coefficients preserves constructibility on the small étale site. -/
theorem finiteEtaleExtendScalars_constructible [Finite R] [Finite S] {X : Scheme.{0}} (M : EtaleModules.{0,0} R X)
    (c : IsConstructibleEtaleModule R M) : IsConstructibleEtaleModule S ((ind X).obj M) := by
  let B := BigEtaleSite.containing X
  have mem := BigEtaleSite.contains_containing X
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf S B mem _).mpr
    (isConstructibleEtaleModule_etaleModuleExtendScalars B (B.obj X mem) ρ _
      ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf R B mem _).mp c))

variable [Finite R] [Finite S] (flat : ρ.Flat) (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "P" A:arg => vectorBoundedConstructible k m A

include flat in
/-- Exact scalar extension on bounded constructible étale complexes. -/
@[expose] def boundedConstructibleFlatExtend :
    (P R).FullSubcategory ⥤ (P S).FullSubcategory := by
  let T := ind (V)
  let adj := etaleModuleExtendScalarsAdj ρ (V)
  have : T.IsLeftAdjoint := adj.isLeftAdjoint
  have : T.Additive := adj.left_adjoint_additive
  have : PreservesFiniteLimits T := flatEtaleExtendScalars_preservesFiniteLimits ρ flat _
  apply (P S).lift ((P R).ι ⋙ T.mapDerivedCategoryPlus)
  intro X
  obtain ⟨⟨⟨a,l⟩,⟨b,h⟩⟩,co⟩ := X.property
  let e (i : ℤ) := (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso T i).app X.obj.obj
  exact ⟨⟨⟨a,fun i hi ↦ (T.map_isZero (l i hi)).of_iso (e i)⟩,
    ⟨b,fun i hi ↦ (T.map_isZero (h i hi)).of_iso (e i)⟩⟩,
    fun i ↦ (IsConstructibleEtaleModule S).prop_of_iso (e i).symm (finiteEtaleExtendScalars_constructible ρ _ (co i))⟩

local notation "L" => boundedConstructibleFlatExtend ρ flat k m
local notation "U" => boundedConstructibleFiniteRingRestrict ρ k m

/-- On the bounded constructible subcategories, flat extension is still
left adjoint to restriction along the original ring map. -/
def boundedConstructibleFlatAdjunction : (L) ⊣ (U) := by
  let adj := etaleModuleExtendScalarsAdj ρ (V)
  have : (ind (V)).IsLeftAdjoint := adj.isLeftAdjoint
  have : (ind (V)).Additive := adj.left_adjoint_additive
  have : PreservesFiniteLimits (ind (V)) := flatEtaleExtendScalars_preservesFiniteLimits ρ flat _
  let ad := adj.mapDerivedCategoryPlusAdjunction.ofNatIsoRight
    (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus (res (V)))
  exact ad.restrictFullyFaithful (P R).fullyFaithfulι (P S).fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- Flat extension preserves all signed geometric upper support bounds. -/
theorem vectorUpperCondition_flatExtend (Y : (P R).FullSubcategory) (t : ℤ)
    (h : vectorUpperCondition k m R t Y) : vectorUpperCondition k m S t ((L).obj Y) := by
  let T := ind (V)
  let adj := etaleModuleExtendScalarsAdj ρ (V)
  have : T.IsLeftAdjoint := adj.isLeftAdjoint
  have : T.Additive := adj.left_adjoint_additive
  have : PreservesFiniteLimits T := flatEtaleExtendScalars_preservesFiniteLimits ρ flat _
  let E := ModuleCat.extendScalars.{0,0,1} ρ
  have : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj.{1} ρ).isLeftAdjoint
  let forgetR := forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}
  let forgetS := forget₂ (ModuleCat.{1} S) AddCommGrpCat.{1}
  have : PreservesColimits forgetR := ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} R
  have : PreservesColimits forgetS := ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} S
  intro i s n hn gt
  let M := (DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} R (V)) i).obj Y.obj
  let Φ := Scheme.pointSmallEtale s.hom
  have zm : IsZero (Φ.sheafFiber.obj M) := ModuleCat.isZero_iff_subsingleton.mpr
    (AddCommGrpCat.isZero_iff_subsingleton.mp ((h i s n hn gt).of_iso ((Φ.sheafFiberCompIso forgetR).app M).symm))
  let cmp : Φ.sheafFiber.obj (T.obj M) ≅ E.obj (Φ.sheafFiber.obj M) :=
    (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{1} S)).app (M.obj ⋙ E) ≪≫
      (Φ.presheafFiberCompIso E).app M.obj
  have z := (forgetS.map_isZero ((E.map_isZero zm).of_iso cmp)).of_iso ((Φ.sheafFiberCompIso forgetS).app (T.obj M))
  exact z.of_iso (((etaleModuleForgetAb.{0,0} S (V)) ⋙ smallEtaleStalkAb s.hom).mapIso
    ((StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso T i).app Y.obj.obj))

include flat in
/-- Restriction along a flat map of finite rings preserves the lower
perverse half, tested against every object of upper support over the base. -/
theorem vectorLowerOrthogonal_flatRestrict (Y : (P S).FullSubcategory) (t : ℤ)
    (h : (vectorUpperCondition k m S t).rightOrthogonal Y) :
    (vectorUpperCondition k m R t).rightOrthogonal ((U).obj Y) := by
  let adj := boundedConstructibleFlatAdjunction ρ flat k m
  intro X f upper
  apply (adj.homEquiv X Y).symm.injective
  have extUpper := vectorUpperCondition_flatExtend ρ flat k m X t upper
  exact (h _ extUpper).trans (h _ extUpper).symm

end DimensionGrowth.Fourier
