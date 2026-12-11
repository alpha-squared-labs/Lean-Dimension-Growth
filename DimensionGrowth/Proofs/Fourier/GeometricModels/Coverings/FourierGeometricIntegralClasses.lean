/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAlgebraicTransform

/-! The geometric integral on a class is specified using its actual integral
tower and all its transition maps. This relation makes sense before imposing
the nontriviality of the additive character. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [NeZero (2:Ω)]
    (m : ℕ) (ι : Coeff →+* ℂ) (B : BigEtaleSite.{0}) (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
    (ψ : AddChar k ℂ)
local notation "Stage" => FourierCoefficientStage k ι
local notation "L" E:arg => extensionBoundedLattices Ω m E
local notation "Q" E:arg => (binaryDenominators (L E).FullSubcategory).Q
local notation "cl" => geometricAlgebraicRationalObj k Ω m ι
local notation "A" => geometricAlgebraicRationalComplex k Ω m ι
local notation "G" S:arg => CoefficientSystem.transform (extensionLatticeRestrict Ω m (FourierCoefficientStage.field S))
  (fun n ↦ fieldBoundedCoordinateFourier k Ω m (extensionIntegerCharacter ι ψ (FourierCoefficientStage.field S) (FourierCoefficientStage.contains S ψ) n) B (fourierOriginLift k) j)
  (fun n ↦ extensionGeometricCoordinateFourierRestrict k Ω m B ι ψ (FourierCoefficientStage.field S) (FourierCoefficientStage.contains S ψ) j (Nat.le_succ n))

/-- A pair of classes is represented by lattices over one field, and the
full integral tower of the first lattice is isomorphic to the second. -/
def GeometricIntegralClasses (x y : A) : Prop :=
  ∃ (S : Stage) (X Y : (L S.field).FullSubcategory),
    cl S ((Q S.field).obj X) = x ∧ cl S ((Q S.field).obj Y) = y ∧
    Nonempty (((G S).obj X.obj) ≅ Y.obj)

/-- The operation in the total signature is selected by the integral relation.
Existence and uniqueness for the characters of FOURIER are proved below. -/
def geometricIntegralClass (x : A) : A :=
  @Classical.epsilon _ ⟨x⟩ (GeometricIntegralClasses k Ω m ι B j ψ x)

variable (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "F" => geometricAlgebraicRationalFourier k Ω m ι B j ψ odd nt
local notation "T" S:arg => extensionGeometricLatticeFourierEquivalence k Ω m (FourierCoefficientStage.field S)
    B ι ψ (FourierCoefficientStage.contains S ψ) j odd nt
local notation "C" S:arg => extensionGeometricRationalFourierLatticeSquare k Ω m (FourierCoefficientStage.field S)
    B ι ψ (FourierCoefficientStage.contains S ψ) j odd nt
local notation "Cat" => fun S : Stage ↦ extensionRationalSystems Ω m S.field
local notation "Incl" => fun S U : Stage ↦ S.field ≤ U.field
local notation "Ex" => fun {S U : Stage} (h : S.field ≤ U.field) ↦ extensionFieldChangeRational Ω m h

/-- For the nontrivial characters the integral relation is exactly the graph
of the normalized geometric Fourier permutation. -/
theorem geometricIntegralClasses_iff (x y : A) :
    GeometricIntegralClasses k Ω m ι B j ψ x y ↔ (F) x = y := by
  constructor
  · rintro ⟨S,X,Y,rfl,rfl,⟨e⟩⟩
    rw [geometricAlgebraicRationalFourier_obj]
    exact smallStageClass_eq_of_iso (Cat) (Incl) (Ex) S
      ((C S).app X ≪≫ (Q S.field).mapIso ((L S.field).isoMk (X := (T S).functor.obj X) (Y := Y) e))
  · rintro rfl
    obtain ⟨S,Z,rfl⟩ := geometricAlgebraicRationalObj_surjective k Ω m ι x
    let X := (Q S.field).objPreimage Z
    let e := (Q S.field).objObjPreimageIso Z
    refine ⟨S,X,(T S).functor.obj X,smallStageClass_eq_of_iso (Cat) (Incl) (Ex) S e,?_,⟨Iso.refl _⟩⟩
    rw [geometricAlgebraicRationalFourier_obj]
    exact smallStageClass_eq_of_iso (Cat) (Incl) (Ex) S
      (((C S).app X).symm ≪≫ (extensionGeometricRationalFourierEquivalence k Ω m S.field B ι ψ (S.contains ψ) j odd nt).functor.mapIso e)

/-- Computation of the operation on all geometric input classes. -/
theorem geometricIntegralClass_eq (x : A) : geometricIntegralClass k Ω m ι B j ψ x = (F) x := by
  have graph := geometricIntegralClasses_iff k Ω m ι B j ψ odd nt x
  exact ((graph _).mp (Classical.epsilon_spec ⟨(F) x,(graph _).mpr rfl⟩)).symm

end DimensionGrowth.Fourier
