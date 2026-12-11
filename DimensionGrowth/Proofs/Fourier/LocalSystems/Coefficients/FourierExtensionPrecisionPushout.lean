/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldEnlargementLattices
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPushoutModuleScalars
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrecisionRingPushout
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsDerived
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-! The mixed extension/restriction square is invertible on all bounded
constructible complexes. This comparison comes from the pushout of the
integer rings at the two actual precisions. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (p : R →+* A) (i : R →+* S) (q : S →+* B) (j : A →+* B)
    (push : IsPushout (CommRingCat.ofHom p) (CommRingCat.ofHom i) (CommRingCat.ofHom j) (CommRingCat.ofHom q))
local notation "ind" f:arg X:arg => etaleModuleExtendScalars f X
local notation "res" f:arg X:arg => etaleModuleRestrictScalars f X

/-- On the small étale site the mixed coefficient comparison is computed
on presheaves and then sheafified. -/
def pushoutEtaleModuleScalarIso (X : Scheme.{0}) :
    (res p X) ⋙ (ind i X) ≅ (ind j X) ⋙ (res q X) := by
  let J := X.smallEtaleTopology
  let e := pushoutModuleScalarIso p i q j push
  let comparison := (Functor.whiskeringRight X.Etaleᵒᵖ (ModuleCat.{1} A) (ModuleCat.{1} S)).mapIso e
  let h := sheafComposeNatIso J (ModuleCat.restrictScalars.{1} q)
    (sheafificationAdjunction J (ModuleCat.{1} B)) (sheafificationAdjunction J (ModuleCat.{1} S))
  exact Functor.isoWhiskerLeft (sheafToPresheaf J (ModuleCat.{1} A))
    (Functor.isoWhiskerRight comparison (presheafToSheaf J (ModuleCat.{1} S)) ≪≫
      Functor.isoWhiskerLeft ((Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj (ModuleCat.extendScalars.{0,0,1} j)) h)

variable (k : Type) [Field k] (m : ℕ) {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] (EF : E ≤ F) {s t : ℕ} (st : s ≤ t)
local notation "A" K:arg n:arg => extensionIntegerLevel K n
local notation "P" K:arg n:arg => vectorBoundedConstructible k m (A K n)
local notation "d" K:arg => extensionIntegerReduce K st
local notation "iₗ" n:arg => extensionLevelInclusion EF n
local notation "flat" n:arg => (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1
local notation "Eₗ" n:arg => boundedConstructibleFlatExtend (iₗ n) (flat n) k m
local notation "rₗ" K:arg => boundedConstructibleRestrict (d K) (Ideal.Quotient.factor_surjective _) k m

/-- Forward coefficient extension commutes naturally with restriction to
any higher precision, on the full bounded constructible categories. -/
def extensionFieldChange_precisionIso : (rₗ E) ⋙ (Eₗ t) ≅ (Eₗ s) ⋙ (rₗ F) := by
  let V := Spec (.of (MvPolynomial (Fin m) k))
  have ex (n : ℕ) := etaleModuleExtendScalarsAdj (iₗ n) V
  have (n : ℕ) : (ind (iₗ n) V).IsLeftAdjoint := (ex n).isLeftAdjoint
  have (n : ℕ) : (ind (iₗ n) V).Additive := (ex n).left_adjoint_additive
  have (n : ℕ) : PreservesFiniteLimits (ind (iₗ n) V) := flatEtaleExtendScalars_preservesFiniteLimits _ (flat n) V
  let sheaf := pushoutEtaleModuleScalarIso (d E) (iₗ t) (d F) (iₗ s) (extensionLevelInclusion_ringPushout EF st) V
  let comp := mapDerivedCategoryPlusCompIso (res (d E) V) (ind (iₗ t) V) ≪≫ mapDerivedCategoryPlusNatIso sheaf ≪≫
    (mapDerivedCategoryPlusCompIso (ind (iₗ s) V) (res (d F) V)).symm
  apply ((P F t).fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (P E s).ι comp

end DimensionGrowth.Fourier
