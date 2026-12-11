/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallBoundedConstructible
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallCoefficientSystems
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalFieldComparison

/-! Small isomorphism classes of rational constructible complexes with finite
fields of definition inside the algebraic closure of the 2-adic numbers.
Classes are identified along the actual coefficient extension functors. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [Fintype k] (m : ℕ) (ι : Coeff →+* ℂ)

/-- Finite fields of definition containing all character values over the fixed ground field. -/
structure FourierCoefficientStage where
  field : IntermediateField ℚ_[2] (PadicAlgCl 2)
  finite : FiniteDimensional ℚ_[2] field
  contains : ∀ χ : AddChar k ℂ, characterCoefficientField ι χ ≤ field
attribute [instance] FourierCoefficientStage.finite

/-- Any finite field of coefficients embeds in a stage after adjoining the values of the characters. -/
theorem exists_fourierCoefficientStage (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E] :
    ∃ T : FourierCoefficientStage k ι, E ≤ T.field :=
  ⟨⟨E ⊔ ⨆ χ : AddChar k ℂ, characterCoefficientField ι χ,inferInstance,fun χ ↦ (le_iSup _ χ).trans le_sup_right⟩,le_sup_left⟩

variable [NeZero (2:k)]
local notation "L" E:arg => extensionBoundedLattices k m E
local notation "D" E:arg => extensionRationalSystems k m E

/-- The complete rational lattice category over any prescribed finite coefficient
field has a small model with objects and arrows in `Type`. -/
theorem essentiallySmall_extensionRationalSystems (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E] :
    EssentiallySmall.{0} (D E) := by
  have (n : ℕ) : EssentiallySmall.{0} (vectorBoundedConstructible k m (extensionIntegerLevel E n)).FullSubcategory :=
    essentiallySmall_boundedConstructible_of_sheafExt k m _ (arithmetic_finiteConstructibleExt k m _ (n+1) (extensionIntegerLevel_twoPow_zero E n))
  have := essentiallySmall_coefficientSystems (extensionLatticeRestrict k m E)
  have : EssentiallySmall.{0} (L E).FullSubcategory := essentiallySmall_of_fully_faithful (L E).ι
  exact essentiallySmall_binaryLocalization (L E).FullSubcategory

/-- Finite-stage isomorphism classes have representatives in the small universe. -/
instance rationalStageSkeletonSmall (T : FourierCoefficientStage k ι) : Small.{0} (Skeleton (D T.field)) := by
  have := essentiallySmall_extensionRationalSystems k m T.field
  apply small_skeleton_of_essentiallySmall

local notation "Cat" => fun T : FourierCoefficientStage k ι ↦ D T.field

/-- Small representatives at all fields of definition, prior to the coefficient enlargement relation. -/
abbrev RationalStageRepresentative := SmallStageObject (Cat)
local notation "Rep" => RationalStageRepresentative k m ι

/-- The class of a specified rational complex at a specified stage. -/
abbrev rationalStageRepresentative := smallStageObjectMk (Cat)

/-- Recover a complex in its original finite coefficient category. -/
abbrev rationalStageDecode := smallStageObjectOut (Cat)

/-- Recovering an encoded object preserves its isomorphism class at its own stage. -/
abbrev rationalStageDecodeIso := smallStageObjectOutIso (Cat)

/-- Encoding a recovered object returns the original representative. -/
abbrev rationalStageRepresentative_decode := smallStageObjectMk_out (Cat)

local notation "Incl" => fun T U : FourierCoefficientStage k ι ↦ T.field ≤ U.field
local notation "Ex" => fun {T U : FourierCoefficientStage k ι} (h : T.field ≤ U.field) ↦ extensionFieldChangeRational k m h

/-- An elementary coefficient enlargement includes isomorphism in the enlarged category. -/
abbrev coefficientStageEnlargement := smallStageExtension (Cat) (Incl) (Ex)

/-- The set of algebraic-coefficient objects, modulo isomorphism and finite change of field. -/
abbrev algebraicRationalComplex : Type := SmallStageQuotient (Cat) (Incl) (Ex)

/-- Map any finite-coefficient rational object to its algebraic-coefficient class. -/
abbrev algebraicRationalObj := smallStageClass (Cat) (Incl) (Ex)

/-- Isomorphisms and extension of scalars give equal algebraic-coefficient classes. -/
abbrev algebraicRationalObj_eq_of_extension := smallStageClass_eq_of_extension (Cat) (Incl) (Ex)

/-- Isomorphism at a single field already gives equality before any enlargement. -/
abbrev algebraicRationalObj_eq_of_iso := smallStageClass_eq_of_iso (Cat) (Incl) (Ex)

/-- Every class has a representative over a single finite field of definition. -/
abbrev algebraicRationalObj_surjective := smallStageClass_surjective (Cat) (Incl) (Ex)

end DimensionGrowth.Fourier
