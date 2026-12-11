/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionMiddleSupport
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricRationalSystems
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldPerverseSupport
import all DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFiniteSupportHeart

/-! Geometric Fourier preserves and reflects middle perversity and simplicity on
affine space over a countable extension of the field of the character. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Countable Ω] (m : ℕ) (E : IntermediateField ℚ_[2] (PadicAlgCl 2))
    [FiniteDimensional ℚ_[2] E]
local notation "P" => extensionBoundedLattices Ω m E
local notation "Q" => (binaryDenominators (P).FullSubcategory).Q
local notation "D" => extensionRationalSystems Ω m E

local notation "U" t:arg => extensionRationalUpper Ω m E t
local notation "M" => extensionRationalMiddle Ω m E

variable [Fintype k] (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (inc : characterCoefficientField ι ψ ≤ E) (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "T" => extensionGeometricLatticeFourierEquivalence k Ω m E B ι ψ inc j odd nt
local notation "F" => extensionGeometricRationalFourierEquivalence k Ω m E B ι ψ inc j odd nt

theorem extensionGeometricLatticeUpper_transform_iff (X : (P).FullSubcategory) (t : ℤ) :
    extensionLatticeUpper Ω m E t ((T).functor.obj X) ↔ extensionLatticeUpper Ω m E t X := by
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  apply forall_congr'
  intro n
  exact fieldBoundedCoordinateFourier_upper_iff k Ω m _ B (fourierOriginLift k) j IsCofiltered.nonempty.some
    (extensionIntegerCharacter_sum ι ψ E inc odd nt n) (extensionIntegerCardUnit ι ψ E inc odd n) (X.obj.level n) t

/-- Fourier preserves and reflects the geometric upper bounds in this
field's rational category. -/
theorem extensionGeometricRationalUpper_transform_iff (Y : (D)) (t : ℤ) : (U t) ((F).functor.obj Y) ↔ (U t) Y := by
  let c := extensionGeometricRationalFourierLatticeSquare k Ω m E B ι ψ inc j odd nt
  let b := extensionGeometricLatticeUpper_transform_iff k Ω m E B ι ψ inc j odd nt
  have iso {X Y : (P).FullSubcategory} (e : X ≅ Y) (h : extensionLatticeUpper Ω m E t X) :
      extensionLatticeUpper Ω m E t Y := fun n ↦
    (vectorUpperCondition Ω m (extensionIntegerLevel E n) t).prop_of_iso
      ((CoefficientSystem.evaluation n).mapIso ((P).ι.mapIso e)) (h n)
  constructor
  · rintro ⟨Z,⟨e⟩⟩
    let X := (T).functor.objPreimage Z.obj
    let v := (T).functor.objObjPreimageIso Z.obj
    exact ⟨⟨X,(b X t).mp (iso v.symm Z.property)⟩,
      ⟨(F).functor.preimageIso (c.app X ≪≫ (Q).mapIso v ≪≫ e)⟩⟩
  · rintro ⟨X,⟨e⟩⟩
    exact ⟨⟨(T).functor.obj X.obj,(b X.obj t).mpr X.property⟩,
      ⟨(c.app X.obj).symm ≪≫ (F).functor.mapIso e⟩⟩

theorem extensionGeometricRationalMiddle_transform_iff (Y : (D)) : (M) ((F).functor.obj Y) ↔ (M) Y :=
  and_congr (extensionGeometricRationalUpper_transform_iff k Ω m E B ι ψ inc j odd nt Y 0)
    (rightOrthogonal_iff_of_equivalence (F).functor (U (-1))
      (fun X ↦ extensionGeometricRationalUpper_transform_iff k Ω m E B ι ψ inc j odd nt X (-1)) Y)

/-- All normalized transforms act on the same full rational middle subcategory
over a field containing the corresponding characters. -/
@[expose] def extensionGeometricRationalMiddleFourier : (M).FullSubcategory ≌ (M).FullSubcategory := by
  apply (F).congrFullSubcategory
  funext Y
  exact propext (extensionGeometricRationalMiddle_transform_iff k Ω m E B ι ψ inc j odd nt Y)

theorem extensionGeometricRationalMiddle_simple_iff (Y : (M).FullSubcategory) :
    Simple ((extensionGeometricRationalMiddleFourier k Ω m E B ι ψ inc j odd nt).functor.obj Y) ↔ Simple Y :=
  simple_obj_iff _ Y

end DimensionGrowth.Fourier
