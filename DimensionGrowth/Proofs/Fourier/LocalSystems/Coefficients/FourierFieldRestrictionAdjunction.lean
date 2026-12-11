/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldRestrictionLattices
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrecisionTransitionMate
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTransformSquare
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierFaithfulFieldEnlargement
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierSystemAdjointPair
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems
import Mathlib.CategoryTheory.Localization.Adjunction

/-! The reverse coefficient adjunction on whole bounded lattices and their
binary localization. The right adjoint is the original scalar extension,
including its original maps between precisions. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] (m : ℕ) {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] (EF : E ≤ F)
local notation "ρ" n:arg => extensionLevelInclusion EF n
local notation "flat" n:arg => (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1
local notation "ind" n:arg => boundedConstructibleFlatExtend (ρ n) (flat n) k m
local notation "ad" n:arg => boundedConstructibleFlatAdjunction (ρ n) (flat n) k m
local notation "sq" n:arg => extensionFieldChange_precisionIso k m EF (Nat.le_succ n)
local notation "lat" K:arg => extensionBoundedLattices k m K
local notation "U" => extensionFieldRestrictionLattices k m EF
local notation "L" => extensionFieldChangeLattices k m EF
local notation "Q" K:arg => (binaryDenominators (lat K).FullSubcategory).Q

private def forwardSystemsIso :
    CoefficientSystem.changeSystems (G := fun n ↦ ind n) (fun n ↦ sq n) ≅ extensionFieldChangeSystems k m EF := by
  refine NatIso.ofComponents (fun X ↦ CoefficientSystem.isoMk (fun n ↦ Iso.refl ((ind n).obj (X.level n))) (fun n ↦ ?_)) ?_
  · change ((ind (n+1)).map (X.transition n) ≫ (sq n).hom.app (X.level n)) ≫
        (extensionLatticeRestrict k m F n).map (𝟙 ((ind n).obj (X.level n))) =
        𝟙 ((ind (n+1)).obj (X.level (n+1))) ≫ CoefficientSystem.extendTransition (fun j ↦ ad j)
          (extensionLevelInclusion_reductionSquare k m EF) n (X.transition n)
    rw [(extensionLatticeRestrict k m F n).map_id]
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (CoefficientSystem.extendTransition_eq_map_comp (fun j ↦ ad j)
      (extensionLevelInclusion_reductionSquare k m EF) (fun j ↦ sq j)
      (extensionFieldChange_precisionIso_unit k m EF) n (X.transition n)).symm
  · intro X Y f
    apply CoefficientSystem.Hom.ext
    funext n
    change (ind n).map (f.app n) ≫ 𝟙 _ = 𝟙 _ ≫ (ind n).map (f.app n)
    rw [Category.comp_id,Category.id_comp]

/-- On compatible bounded lattices, restriction is a left adjoint to the
original forward extension even when the extension of coefficient fields ramifies. -/
def extensionFieldRestrictionLattices_adjunction : (U) ⊣ (L) := by
  let a := (CoefficientSystem.changeSystemsAdjunction (fun n ↦ extensionLevelInclusion_reverseAdjunction EF k m n)
    (fun n ↦ sq n)).ofNatIsoRight (forwardSystemsIso k m EF)
  exact a.restrictFullyFaithful (lat F).fullyFaithfulι (lat E).fullyFaithfulι (Iso.refl _) (Iso.refl _)

instance extensionFieldRestrictionLattices_additive : (U).Additive where
  map_add {X Y f g} := by
    apply (lat E).ι.map_injective
    apply CoefficientSystem.Hom.ext
    funext n
    apply (vectorBoundedConstructible k m (extensionIntegerLevel E n)).ι.map_injective
    exact (etaleModuleRestrictScalars (ρ n) _).mapDerivedCategoryPlus.map_add (f := (f.hom.app n).hom) (g := (g.hom.app n).hom)

/-- Scalar restriction after inverting two on whole lattices. -/
@[expose] def extensionFieldRestrictionRational : extensionRationalSystems k m F ⥤ extensionRationalSystems k m E :=
  binaryRationalFunctor (U)
local notation "V" => extensionFieldRestrictionRational k m EF
local notation "H" => extensionFieldChangeRational k m EF

/-- Scalar restriction still has the actual rational forward extension as right adjoint. -/
def extensionFieldRestrictionRational_adjunction : (V) ⊣ (H) := by
  letI : CatCommSq (U) (Q F) (Q E) (V) := ⟨(binaryRationalComparison (U)).symm⟩
  letI : CatCommSq (L) (Q E) (Q F) (H) := ⟨(extensionFieldChangeRationalSquare k m EF).symm⟩
  exact (extensionFieldRestrictionLattices_adjunction k m EF).localization (Q F) (binaryDenominators (lat F).FullSubcategory)
    (Q E) (binaryDenominators (lat E).FullSubcategory) (V) (H)

/-- Restricting an upper rational object preserves the bound witnessed by its lattice. -/
theorem extensionFieldRestrictionRational_upper (X : extensionRationalSystems k m F) (b : ℤ)
    (upper : extensionRationalUpper k m F b X) : extensionRationalUpper k m E b ((V).obj X) := by
  obtain ⟨Y,⟨e⟩⟩ := upper
  exact ⟨⟨(U).obj Y.obj,(extensionFieldRestrictionLattices_upper_iff k m EF Y.obj b).mpr Y.property⟩,
    ⟨((binaryRationalComparison (U)).app Y.obj).symm ≪≫ (V).mapIso e⟩⟩

/-- Every rational lower bound ascends and descends, with arbitrary upper
objects as tests and without a compatibility hypothesis on truncation lattices. -/
theorem extensionFieldChangeRational_lower_iff_all (Y : extensionRationalSystems k m E) (b : ℤ) :
    (extensionRationalUpper k m F b).rightOrthogonal ((H).obj Y) ↔
      (extensionRationalUpper k m E b).rightOrthogonal Y := by
  refine ⟨extensionFieldChangeRational_descendLower k m EF Y b,?_⟩
  intro h X f upper
  let a := extensionFieldRestrictionRational_adjunction k m EF
  let e := a.homEquiv X Y
  have hz := h (e.symm f) (extensionFieldRestrictionRational_upper k m EF X b upper)
  rw [← e.apply_symm_apply f,hz,Adjunction.homEquiv_unit,(H).map_zero,comp_zero]

/-- Enlargement of the field of definition acts on the rational middle subcategories. -/
@[expose] def rationalMiddleCoefficientExtension : (extensionRationalMiddle k m E).FullSubcategory ⥤
    (extensionRationalMiddle k m F).FullSubcategory :=
  (extensionRationalMiddle k m F).lift ((extensionRationalMiddle k m E).ι ⋙ (H)) (fun X ↦
    ⟨extensionFieldChangeRational_upper k m EF X.obj 0 X.property.1,
      (extensionFieldChangeRational_lower_iff_all k m EF X.obj (-1)).mpr X.property.2⟩)

end DimensionGrowth.Fourier
