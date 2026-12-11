/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrecisionRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalarsNoncomm
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso

/-! Restriction along any map of finite coefficient rings preserves bounded
constructibility and preserves and reflects all perverse upper support bounds. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

local notation "A" R:arg T:arg => EtaleModules.{0,0} R T
local notation "res" ρ:arg T:arg => etaleModuleRestrictScalars ρ T

/-- The finite stalk modules on each constructible stratum remain finite
after restriction to the smaller coefficient ring. -/
theorem finiteRingRestriction_constructible {R Λ : Type} [CommRing R] [CommRing Λ] [Finite R] [Finite Λ]
    (ρ : R →+* Λ) {T : Scheme.{0}} (F : A Λ T) (c : IsConstructibleEtaleModule Λ F) :
    IsConstructibleEtaleModule R ((res ρ T).obj F) := by
  let B := BigEtaleSite.containing T
  have mem := BigEtaleSite.contains_containing T
  let Z := B.obj T mem
  let := SmallEtale.hasSheafify_moduleCat.{0,0,0} B Z R
  apply (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf R B mem _).mpr
  apply isConstructibleModuleSheaf_restrictScalars_of_isFG.{0,1} B Z ρ _
    _ ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B mem F).mp c)
  intro E hE
  rw [ModuleCat.isFG_iff] at hE ⊢
  have : Finite E := Module.finite_of_finite Λ
  have : Finite ((ModuleCat.restrictScalars ρ).obj E) := inferInstanceAs (Finite E)
  exact Module.Finite.of_finite

variable {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S] (ρ : R →+* S)
    (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "P" T:arg => vectorBoundedConstructible k m T

/-- Restriction along any finite-ring map on bounded constructible complexes. -/
@[expose] def boundedConstructibleFiniteRingRestrict :
    (P S).FullSubcategory ⥤ (P R).FullSubcategory := by
  let T := etaleModuleRestrictScalars ρ (V)
  apply (P R).lift ((P S).ι ⋙ T.mapDerivedCategoryPlus)
  intro X
  obtain ⟨⟨⟨a,l⟩,⟨b,h⟩⟩,co⟩ := X.property
  let e (i : ℤ) := (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso T i).app X.obj.obj
  exact ⟨⟨⟨a,fun i hi ↦ (T.map_isZero (l i hi)).of_iso (e i)⟩,
    ⟨b,fun i hi ↦ (T.map_isZero (h i hi)).of_iso (e i)⟩⟩,
    fun i ↦ (IsConstructibleEtaleModule R).prop_of_iso (e i).symm (finiteRingRestriction_constructible ρ _ (co i))⟩

/-- Each geometric stalk of every ordinary cohomology group has the same
underlying abelian group after restricting the coefficient ring. -/
theorem vectorUpperCondition_finiteRingRestrict_iff (Y : (P S).FullSubcategory) (t : ℤ) :
    vectorUpperCondition k m R t ((boundedConstructibleFiniteRingRestrict ρ k m).obj Y) ↔
      vectorUpperCondition k m S t Y := by
  let T := etaleModuleRestrictScalars ρ (V)
  let e (i : ℤ) := (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso T i).app Y.obj.obj
  let cmp (i : ℤ) (s : GeometricPoint (V)) := ((etaleModuleForgetAb.{0,0} R (V)) ⋙ smallEtaleStalkAb s.hom).mapIso (e i)
  constructor
  · intro h i s n hn gt
    exact (h i s n hn gt).of_iso (cmp i s).symm
  · intro h i s n hn gt
    exact (h i s n hn gt).of_iso (cmp i s)

end DimensionGrowth.Fourier
