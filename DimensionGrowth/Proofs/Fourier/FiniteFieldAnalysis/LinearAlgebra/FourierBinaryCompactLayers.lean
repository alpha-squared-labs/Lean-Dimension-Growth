/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualProjectedTorsor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ChangeOfRings
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction

/-! Actual scalar comparisons for the successive compact images and inverse
images in the unweighted cell integral. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
  moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Λ : Type} [CommRing Λ] [Finite Λ] (ρ : ZMod 2 →+* Λ)
local notation "E" => (ModuleCat.uliftFunctor.{1,0} (ZMod 2)).obj ((ModuleCat.restrictScalars.{0} ρ).obj (ModuleCat.of Λ Λ))
local notation "C" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) (ModuleCat.{1} (ZMod 2))).obj (E)
local notation "A" R:arg T:arg => EtaleModules.{0,0} R T
local notation "res" T:arg => etaleModuleRestrictScalars ρ T
local notation "I" R:arg f:arg => etaleModuleInverseImage.{0,0} R f
local notation "H" R:arg f:arg j:arg G:arg i:arg => PhasePair.relativeCompactCohomology R f j G i

/-- The scalar extension test retains the prime-field sheaf after forgetting
the finite algebra action and tensoring with the underlying constant vector space. -/
@[expose] def BinaryLayerComparison {X : Scheme.{0}} (F : A Λ X) (G : A (ZMod 2) X) :=
  (res X).obj F ≅ G ⊗ (C X)

private theorem coefficientModule_free (X : Scheme.{0}) : IsLocallyFreeEtaleModule (ZMod 2) (C X) := by
  have : Finite (E) := inferInstanceAs (Finite (ULift.{1} Λ))
  intro U
  obtain ⟨idx,W,g,cov,triv⟩ := isFiniteTypeLocallyConstant_constantSheaf X.smallEtaleTopology (E)
    ((ModuleCat.isFG_iff _).mpr Module.Finite.of_finite) U
  refine ⟨idx,W,g,cov,fun i ↦ ?_⟩
  obtain ⟨M,fg,e⟩ := triv i
  exact ⟨M,⟨inferInstance,(ModuleCat.isFG_iff _).mp fg⟩,e⟩

/-- Inverse image carries the scalar comparison to the inverse image of
the original prime-field layer. -/
def BinaryLayerComparison.inverseImage {X Y : Scheme.{0}} {F : A Λ Y} {G : A (ZMod 2) Y}
    (e : BinaryLayerComparison ρ F G) (v : X ⟶ Y) :
    BinaryLayerComparison ρ ((I Λ v).obj F) ((I (ZMod 2) v).obj G) :=
  ((etaleModuleInverseImageRestrictScalars ρ v).app F).symm ≪≫ (I (ZMod 2) v).mapIso e ≪≫
    (Functor.Monoidal.μIso (I (ZMod 2) v) G (C Y)).symm ≪≫ (Iso.refl _ ⊗ᵢ (etaleModuleInverseImageConstantIso (ZMod 2) v).app (E))

/-- The restricted compact cohomology of a sheaf is the compact
cohomology of its restriction, including negative degrees. -/
private def compactRestrictionIso {X Y : Scheme.{0}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))
    (F : A Λ X) (i : ℤ) : (res Y).obj (H Λ f j F i) ≅ H (ZMod 2) f j ((res X).obj F) i := by
  by_cases neg : i < 0
  · have z (R : Type) [CommRing R] [Finite R] (M : A R X) : IsZero (H R f j M i) := by
      let K := (DerivedCategory.Plus.singleFunctor (A R X) 0).obj M
      have : ((derivedLowerShriek.{0,0} f j R).obj K).IsGE 0 := isGE_derivedLowerShriek_obj R f j K 0
      exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i neg
    exact ((res Y).map_isZero (z Λ F)).isoZero ≪≫ (z (ZMod 2) _).isoZero.symm
  · apply Nonempty.some
    obtain ⟨n,rfl⟩ : ∃ n : ℕ,(n:ℤ)=i := ⟨i.toNat,Int.toNat_of_nonneg (le_of_not_gt neg)⟩
    exact ⟨(nonempty_homology_derivedLowerShriek_restrictScalars_iso ρ f j F n).some.symm⟩

/-- Every ordinary compact image in the two coefficient categories has the
same scalar comparison. Both sides use the supplied compactification. -/
def BinaryLayerComparison.compact {X Y : Scheme.{0}} {F : A Λ X} {G : A (ZMod 2) X}
    (e : BinaryLayerComparison ρ F G) (f : X ⟶ Y) (j : CompactificationOf (Over.mk f)) (i : ℤ) :
    BinaryLayerComparison ρ (H Λ f j F i) (H (ZMod 2) f j G i) := by
  let D := DerivedCategory.Plus.singleFunctor (A (ZMod 2) X) 0 ⋙ derivedLowerShriek.{0,0} f j (ZMod 2) ⋙
    DerivedCategory.Plus.homologyFunctor (A (ZMod 2) Y) i
  let c := ((etaleModuleInverseImageConstantIso (ZMod 2) f).app (E)).symm
  exact compactRestrictionIso ρ f j F i ≪≫ D.mapIso (e ≪≫ (Iso.refl G ⊗ᵢ c)) ≪≫
    PhasePair.relativeCompactTensorIso (ZMod 2) f j G (C Y) (coefficientModule_free ρ Y) i

/-- Lissity of the binary layer implies lissity in the original finite
coefficient category. -/
theorem BinaryLayerComparison.lisse {X : Scheme.{0}} {F : A Λ X} {G : A (ZMod 2) X}
    (e : BinaryLayerComparison ρ F G) (loc : IsFiniteTypeLocallyConstant (ZMod 2) X.smallEtaleTopology G) :
    IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology F := by
  apply finiteRestriction_reflectsLissity ρ
  apply isFiniteTypeLocallyConstant_congr _ _ e.symm
  have tensor := isLocallyConstantWith_tensor (ZMod 2) (ModuleCat.isFG _)
    (fun M ↦ Module.Free (ZMod 2) M ∧ Module.Finite (ZMod 2) M) loc (coefficientModule_free ρ X)
  intro U
  obtain ⟨idx,W,g,cov,triv⟩ := tensor U
  refine ⟨idx,W,g,cov,fun i ↦ ?_⟩
  obtain ⟨_,⟨M,N,fg,free,rfl⟩,iso⟩ := triv i
  have := (ModuleCat.isFG_iff M).mp fg
  have := free.2
  exact ⟨_,(ModuleCat.isFG_iff _).mpr (inferInstanceAs (Module.Finite (ZMod 2) (TensorProduct (ZMod 2) M N))),iso⟩

/-- The initial comparison of the actual finite quadratic coefficient. -/
def finiteKummerLayerComparison {R : Type} [CommRing R] (u : R) (et : Algebra.Etale R (KummerSign.Cover u)) :
    BinaryLayerComparison ρ (finiteKummerCoefficient u et Λ) (finiteKummerCoefficient u et (ZMod 2)) :=
  restrictedFiniteKummerIso ρ u et (by let := ρ.toAlgebra; exact inferInstanceAs (Module.Flat (ZMod 2) Λ))

end DimensionGrowth.Fourier
