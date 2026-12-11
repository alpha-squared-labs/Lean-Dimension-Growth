/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicCoefficientObjects
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallCommonStage
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallStageEquivalences
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierDyadicScalarExtension

/-! Algebraic-coefficient isomorphism classes of actual geometric complexes on
affine space over an algebraically closed field of characteristic different from two. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k Ω : Type) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)]
    (m : ℕ) (ι : Coeff →+* ℂ)
local notation "Stage" => FourierCoefficientStage k ι
local notation "D" E:arg => extensionRationalSystems Ω m E
local notation "Cat" => fun T : Stage ↦ D T.field
local notation "Incl" => fun T U : Stage ↦ T.field ≤ U.field
local notation "Ex" => fun {T U : Stage} (h : T.field ≤ U.field) ↦ extensionFieldChangeRational Ω m h

/-- At each finite field of definition, all geometric complexes and all their
isomorphism classes are represented in the small universe. -/
instance geometricRationalStageSkeletonSmall (T : Stage) : Small.{0} (Skeleton (D T.field)) := by
  have := geometric_essentiallySmall_rationalSystems Ω m T.field
  apply small_skeleton_of_essentiallySmall

/-- Geometric complexes with finite 2-adic fields of definition, up to
isomorphism and genuine finite scalar extension. -/
abbrev geometricAlgebraicRationalComplex : Type := SmallStageQuotient (Cat) (Incl) (Ex)

/-- The class of a geometric rational complex at its finite field of definition. -/
abbrev geometricAlgebraicRationalObj := smallStageClass (Cat) (Incl) (Ex)
local notation "cl" => geometricAlgebraicRationalObj k Ω m ι

/-- Every geometric class has a single representative defined at a finite stage. -/
abbrev geometricAlgebraicRationalObj_surjective := smallStageClass_surjective (Cat) (Incl) (Ex)

/-- Extension of the coefficient field preserves the class of a geometric complex. -/
abbrev geometricAlgebraicRationalObj_eq_of_extension := smallStageClass_eq_of_extension (Cat) (Incl) (Ex)

/-- On the geometric base, equality in the algebraic-coefficient quotient is
equivalent to an actual isomorphism over one finite field containing both fields of definition. -/
theorem geometricAlgebraicRationalObj_eq_iff_commonField {T U : Stage} (X : D T.field) (Y : D U.field) :
    cl T X = cl U Y ↔ ∃ (P : Stage) (a : T.field ≤ P.field) (b : U.field ≤ P.field),
      Nonempty ((extensionFieldChangeRational Ω m a).obj X ≅ (extensionFieldChangeRational Ω m b).obj Y) := by
  apply smallStageClass_eq_iff_common (Cat) (Incl) (Ex) (fun _ ↦ le_rfl)
    (fun a b ↦ a.trans b) _ _ _ X Y
  · intro V W
    exact ⟨⟨V.field ⊔ W.field,inferInstance,fun χ ↦ (V.contains χ).trans le_sup_left⟩,le_sup_left,le_sup_right⟩
  · intro V Z
    exact dyadicRationalFieldChange_id Ω m Z
  · intro V W K a b Z
    exact dyadicRationalFieldChange_comp Ω m a b Z

local notation "M" T:arg => extensionRationalMiddle Ω m (FourierCoefficientStage.field T)

/-- Geometric rational perversity at some finite field of coefficients. -/
abbrev geometricAlgebraicRationalPerverse := smallStageProperty (Cat) (Incl) (Ex) (fun T ↦ M T)

/-- A geometric middle representative which stays simple under every finite
extension of its field of coefficients. -/
def geometricStageAbsolutelySimple (T : Stage) : ObjectProperty (D T.field) := fun X ↦
  ∃ h : (M T) X, simpleAtAllFiniteExtensions Ω m (⟨X,h⟩ : (M T).FullSubcategory)

/-- Algebraic-coefficient classes represented by geometrically defined
perverse objects which remain simple after all finite coefficient extensions. -/
abbrev geometricAlgebraicRationalSimplePerverse := smallStageProperty (Cat) (Incl) (Ex) (geometricStageAbsolutelySimple k Ω m ι)

end DimensionGrowth.Fourier
