/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCoefficientObjects
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricRationalComparison

/-! The normalized Fourier permutation of actual geometric complexes with
algebraic 2-adic coefficients, computed in a finite field of definition. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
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
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "Stage" => FourierCoefficientStage k ι
local notation "D" T:arg => extensionRationalSystems Ω m (FourierCoefficientStage.field T)
local notation "Cat" => fun T : Stage ↦ D T
local notation "Incl" => fun T U : Stage ↦ T.field ≤ U.field
local notation "Ex" => fun {T U : Stage} (h : T.field ≤ U.field) ↦ extensionFieldChangeRational Ω m h
local notation "T" S:arg => extensionGeometricRationalFourierEquivalence k Ω m (FourierCoefficientStage.field S)
  B ι ψ (FourierCoefficientStage.contains S ψ) j odd nt
local notation "stage" => fun S : Stage ↦ T S
local notation "A" => geometricAlgebraicRationalComplex k Ω m ι
local notation "cl" => geometricAlgebraicRationalObj k Ω m ι

private theorem geometricStageSquare (S U : Stage) (h : S.field ≤ U.field) (X : D S) :
    Nonempty ((extensionFieldChangeRational Ω m h).obj ((T S).functor.obj X) ≅
      (T U).functor.obj ((extensionFieldChangeRational Ω m h).obj X)) :=
  geometricRationalFourier_compare k Ω m h B ι ψ (S.contains ψ) j odd nt X
local notation "sq" => geometricStageSquare k Ω m ι B j ψ odd nt

/-- Fourier is a bijection on all geometric algebraic-coefficient complexes,
including complexes not required to descend to the finite ground field. -/
def geometricAlgebraicRationalFourier : A ≃ A := smallStageEquivalence (Cat) (Incl) (Ex) (stage) (sq)
local notation "F" => geometricAlgebraicRationalFourier k Ω m ι B j ψ odd nt

/-- On every finite geometric representative the quotient action is induced
by the actual integral with the original arithmetic Artin–Schreier character. -/
theorem geometricAlgebraicRationalFourier_obj (S : Stage) (X : D S) :
    (F) (cl S X) = cl S ((T S).functor.obj X) :=
  smallStageEquivalence_obj (Cat) (Incl) (Ex) (stage) (sq) S X

/-- A predicate invariant under the geometric Fourier functor at every stage
is preserved and reflected on algebraic-coefficient isomorphism classes. -/
theorem geometricAlgebraicRationalFourier_property_iff (P : ∀ S : Stage, ObjectProperty (D S))
    [∀ S, (P S).IsClosedUnderIsomorphisms]
    (h : ∀ (S : Stage) (X : D S), P S ((T S).functor.obj X) ↔ P S X) (x : A) :
    smallStageProperty (Cat) (Incl) (Ex) P ((F) x) ↔ smallStageProperty (Cat) (Incl) (Ex) P x :=
  smallStageEquivalence_property_iff (Cat) (Incl) (Ex) (stage) (sq) P h x

end DimensionGrowth.Fourier
