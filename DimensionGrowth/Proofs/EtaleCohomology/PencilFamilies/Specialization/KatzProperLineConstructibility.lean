/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibleHomology
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactIdentityComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.Transition

/-! The local systems on the parameter line in Katz, Corollary 14.
Constructibility of the original higher direct image at finite cyclic precision. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Katz
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
section AffineBase
variable {A : Type} [CommRing A] {X : Scheme.{0}}
local notation "Y" => Spec (.of A)
variable (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f] (m : ℕ) [NeZero m] (i : ℕ)
local notation "Λ" => ZMod m
local notation "M" => ModuleCat.{1} (Λ)
local notation "cst" => (constantSheaf X.smallEtaleTopology (M)).obj (ModuleCat.of (Λ) (ULift.{1} (Λ)))
local notation "F" => ((etaleModuleDirectImage.{0,0} (Λ) f).rightDerived i).obj (cst)
local notation "B" => BigEtaleSite.ofSet ({X,(Y)} : Set Scheme.{0})
local notation "S" => (B).obj (Y) (BigEtaleSite.contains_ofSet _ (Set.mem_insert_of_mem _ (Set.mem_singleton (Y))))

local notation "Φ" => derivedLowerShriek.{0,0} f (CompactificationOf.ofProper f) (Λ)
local notation "single" => (DerivedCategory.Plus.singleFunctor _ 0).obj (cst)

private def properLineDerivedIso : (F) ≅ (DerivedCategory.Plus.homologyFunctor _ (i : ℤ)).obj ((Φ).obj (single)) := by
  let e : derivedLowerShriek.{0,0} f (CompactificationOf.ofProper f) (Λ) ≅ etaleModuleDerivedDirectImage (Λ) f :=
    Functor.isoWhiskerRight (Functor.rightDerivedFunctorPlusIdIsoOf _ (etaleModuleExtensionByZeroIdIso.{0,0} (Λ) _)) _ ≪≫ Functor.leftUnitor _
  let derived := (DerivedCategory.Plus.homologyFunctor _ (i : ℤ)).mapIso (e.app ((DerivedCategory.Plus.singleFunctor _ 0).obj (cst)))
  let indexed := (Stacks.DerivedIndexing.rightDerivedIso (etaleModuleDirectImage.{0,0} (Λ) f) i).app (cst)
  exact indexed ≪≫ derived.symm

/-- Every finite cyclic higher direct image of a proper family on the affine line is constructible. -/
theorem properAffine_constructible [IsNoetherianRing A] : IsBigSiteConstructibleEtaleModule (B) (S) (Λ)
    (((etaleModuleDirectImage.{0,0} (Λ) f).rightDerived i).obj (cst)) := by
  let T := (B).obj X (BigEtaleSite.contains_ofSet _ (Set.mem_insert X _))
  have : IsNoetherian (S).obj := inferInstanceAs (IsNoetherian (Y))
  have : CompactSpace T.obj := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace T.obj := quasiSeparatedSpace_of_quasiSeparated f
  have hc := isConstructibleEtaleModule_constantSheaf_of_finite (B) T (Λ) (ModuleCat.of (Λ) (ULift.{1} (Λ)))
    (Module.Finite.equiv (ULift.moduleEquiv.symm : (Λ) ≃ₗ[Λ] ULift.{1} (Λ)))
  have ht := isTorsionEtaleModule_of_natCast_eq_zero (Λ) m (Nat.pos_of_ne_zero (NeZero.ne m)) (ZMod.natCast_self m) (cst)
  have := isWeakSerreClass_isBigSiteConstructibleEtaleModule (B) (S) (Λ)
  apply ((IsBigSiteConstructibleEtaleModule (B) (S) (Λ)).prop_iff_of_iso (properLineDerivedIso f m i)).2
  exact @lowerShriekConstructibilityInput (B) T (S) ‹_› f IsProper.toIsSeparated IsProper.toLocallyOfFiniteType
    inferInstance (CompactificationOf.ofProper f) (Λ) _ _ (cst) hc ht i

/-- A single upper cutoff kills all higher cyclic direct images of the given proper family. -/
theorem properAffine_eventuallyZero : ∃ N : ℕ, ∀ i : ℕ, N < i →
    Limits.IsZero (((etaleModuleDirectImage.{0,0} (Λ) f).rightDerived i).obj (cst)) := by
  let embed := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (Λ) X) 0
  have killed : m • 𝟙 (embed.obj (cst)) = 0 := by
    rw [← embed.map_id,← embed.map_nsmul,zmodSheaf_nsmul_id X.smallEtaleTopology m _,embed.map_zero]
  obtain ⟨N,bound,_⟩ := exists_bounded_derivedLowerShriek (Λ) f (CompactificationOf.ofProper f)
  obtain ⟨_,_,_,upper⟩ := bound (embed.obj (cst))
    (isTorsionPlus_of_nsmul_id_eq_zero _ m (Nat.pos_of_ne_zero (NeZero.ne m)) killed)
  have := upper 0 (inferInstanceAs ((embed.obj (cst)).IsLE 0))
  exact ⟨N,fun i hi ↦ Limits.IsZero.of_iso
    (DerivedCategory.isZero_of_isLE (DerivedCategory.Plus.ι.obj ((Φ).obj (embed.obj (cst)))) (0 + N) (i : ℤ) (by omega))
    (properLineDerivedIso f m i)⟩

end AffineBase

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (Polynomial K)))
    [IsProper f] (m : ℕ) [NeZero m] (i : ℕ)
local notation "Y" => Spec (.of (Polynomial K))
local notation "Λ" => ZMod m
local notation "cst" => (constantSheaf X.smallEtaleTopology (ModuleCat.{1} (Λ))).obj (ModuleCat.of (Λ) (ULift.{1} (Λ)))
local notation "B" => BigEtaleSite.ofSet ({X,(Y)} : Set Scheme.{0})
local notation "S" => (B).obj (Y) (BigEtaleSite.contains_ofSet _ (Set.mem_insert_of_mem _ (Set.mem_singleton (Y))))

/-- Every finite cyclic higher direct image of a proper family on the affine line is constructible. -/
theorem properLine_constructible : IsBigSiteConstructibleEtaleModule (B) (S) (Λ)
    (((etaleModuleDirectImage.{0,0} (Λ) f).rightDerived i).obj (cst)) :=
  properAffine_constructible f m i

/-- A single upper cutoff kills all higher cyclic direct images of the given proper family. -/
theorem properLine_eventuallyZero : ∃ N : ℕ, ∀ i : ℕ, N < i →
    Limits.IsZero (((etaleModuleDirectImage.{0,0} (Λ) f).rightDerived i).obj (cst)) :=
  properAffine_eventuallyZero f m

end DimensionGrowth.Katz
