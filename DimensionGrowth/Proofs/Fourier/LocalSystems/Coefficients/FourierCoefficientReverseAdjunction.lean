/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientCoextension
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFlatCoefficientAdjunction
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowCoreflection
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionUnboundedSource

/-! Restriction to a finite 2-adic coefficient field is also a left
adjoint of forward scalar extension at every positive precision. The
reverse adjunction comes from the same integral pairing at all levels. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (e : (ModuleCat.extendScalars ρ : ModuleCat.{1} R ⥤ ModuleCat.{1} S) ≅ ModuleCat.coextendScalars ρ)

/-- A multiplicative coefficient pairing on modules induces the reverse
adjunction on the small étale site, after sheafifying the tensor product. -/
def etaleCoefficientReverseAdjunction (X : Scheme.{0}) :
    etaleModuleRestrictScalars ρ X ⊣ etaleModuleExtendScalars ρ X := by
  let J := X.smallEtaleTopology
  let A := ModuleCat.{1} R
  let B := ModuleCat.{1} S
  let cmp := (Functor.whiskeringRight X.Etaleᵒᵖ A B).mapIso e
  let first := Functor.isoWhiskerLeft (sheafToPresheaf J A) (Functor.isoWhiskerRight cmp (presheafToSheaf J B))
  let second := Functor.isoWhiskerLeft (etaleModuleCoextendScalars ρ X) (asIso (sheafificationAdjunction J B).counit)
  let pair : etaleModuleExtendScalars ρ X ≅ etaleModuleCoextendScalars ρ X := first ≪≫ second
  exact (etaleModuleCoextendScalarsAdj ρ X).ofNatIsoRight pair.symm

/-- Bounded constructible complexes retain the reverse adjunction. -/
def boundedCoefficientReverseAdjunction [Finite R] [Finite S] (flat : ρ.Flat) (k : Type) [Field k] (m : ℕ) :
    boundedConstructibleFiniteRingRestrict ρ k m ⊣ boundedConstructibleFlatExtend ρ flat k m := by
  let X := Spec (.of (MvPolynomial (Fin m) k))
  let T := etaleModuleExtendScalars ρ X
  let G := etaleModuleRestrictScalars ρ X
  let ext := etaleModuleExtendScalarsAdj ρ X
  have : T.IsLeftAdjoint := ext.isLeftAdjoint
  have : T.Additive := ext.left_adjoint_additive
  have : PreservesFiniteLimits T := flatEtaleExtendScalars_preservesFiniteLimits ρ flat X
  let adj := etaleCoefficientReverseAdjunction ρ e X
  have : T.IsRightAdjoint := adj.isRightAdjoint
  let der := adj.mapDerivedCategoryPlusAdjunction.ofNatIsoRight (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus T)
  exact der.restrictFullyFaithful (vectorBoundedConstructible k m S).fullyFaithfulι
    (vectorBoundedConstructible k m R).fullyFaithfulι (Iso.refl _) (Iso.refl _)

variable {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]
    (EF : E ≤ F)
local notation "ind" n:arg => boundedConstructibleFlatExtend (extensionLevelInclusion EF n)
  ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1)

/-- For any inclusion of finite 2-adic coefficient fields, including
ramified inclusions, one integral dual generator supplies all reverse
adjunctions on the bounded constructible categories. -/
def extensionLevelInclusion_reverseAdjunction (k : Type) [Field k] (m n : ℕ) :
    boundedConstructibleFiniteRingRestrict (extensionLevelInclusion EF n) k m ⊣ (ind n) k m := by
  classical
  let D := extensionIntegerInclusion_dualCoordinates EF
  let u := D.choose_spec.choose
  let v := D.choose_spec.choose_spec.choose
  let form := D.choose_spec.choose_spec.choose_spec.choose
  have h := D.choose_spec.choose_spec.choose_spec.choose_spec
  exact boundedCoefficientReverseAdjunction _ (coefficientExtensionCoextensionIso _ (form n) (h.1 n)
    (fun i ↦ Ideal.Quotient.mk _ (u i)) (fun i ↦ Ideal.Quotient.mk _ (v i))
    (fun x ↦ (h.2.2 n x).1) (fun x ↦ (h.2.2 n x).2)) _ k m

end DimensionGrowth.Fourier
