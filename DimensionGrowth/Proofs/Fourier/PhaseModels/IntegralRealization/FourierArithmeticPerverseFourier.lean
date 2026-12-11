/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticOrderTruncations
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseTransformTruncations
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

/-! Laumon's normalized Fourier transform on the middle-perverse heart over
the finite ground field at every positive integral coefficient precision.
The truncation triangles come from arithmetic ordinary images and purity. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (m : ℕ)
    (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E]
    (odd : ringChar k ≠ 2) (n : ℕ)
local notation "A" => extensionIntegerLevel E n

/-- The actual middle t-structure on bounded constructible complexes over
the original odd finite field, in every affine dimension and precision. -/
@[expose] def arithmeticExtensionPerverseTStructure :
    TStructure (vectorBoundedConstructible k m (A)).FullSubcategory := by
  have : NeZero (2 : k) := ⟨Ring.two_ne_zero odd⟩
  exact vectorPerverseTStructure k m (A) (extensionIntegerLevel_arithmeticPerverseTruncations k m n E)

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (inc : characterCoefficientField ι ψ ≤ E)
    (B : BigEtaleSite.{0}) (j : CompactificationOf (Over.mk (fourierVectorBase k m))) (nt : ψ ≠ 1)
local notation "t" => arithmeticExtensionPerverseTStructure k m E odd n
local notation "F" => boundedConstructibleVectorTransform k m (A) (extensionIntegerCharacter ι ψ E inc n)
  B (fourierOriginLift k) j

/-- Every perverse interval, including a single perverse degree, commutes
naturally with normalized Fourier over the original finite field. -/
def arithmeticFourierPerverseWindowIso (a b : ℤ) :
    (t).truncGELE a b ⋙ (F) ≅ (F) ⋙ (t).truncGELE a b := by
  have : NeZero (2 : k) := ⟨Ring.two_ne_zero odd⟩
  exact extensionFourierPerverseWindowIso k m ι ψ E inc B j odd nt n
    (extensionIntegerLevel_arithmeticPerverseTruncations k m n E) a b

/-- The finite-precision normalized integral restricts to an equivalence
of the arithmetic perverse heart itself. -/
@[expose] def arithmeticPerverseHeartFourier : (t).heart.FullSubcategory ≌ (t).heart.FullSubcategory := by
  have : NeZero (2 : k) := ⟨Ring.two_ne_zero odd⟩
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  have := extensionIntegerFourier_isEquivalence ι ψ E inc m B j odd nt n
  apply (F).asEquivalence.congrFullSubcategory
  funext X
  apply propext
  change (t).heart ((F).obj X) ↔ (t).heart X
  rw [(t).mem_heart_iff,(t).mem_heart_iff]
  have h := boundedConstructibleVectorTransform_perverseBounds k m (A) _ B (fourierOriginLift k) j
    IsCofiltered.nonempty.some (extensionIntegerCharacter_sum ι ψ E inc odd nt n)
    (extensionIntegerCardUnit ι ψ E inc odd n) (extensionIntegerLevel_arithmeticPerverseTruncations k m n E) X 0
  exact and_congr h.1 h.2

/-- Simplicity in the genuine finite-precision perverse heart is preserved
and reflected by the arithmetic integral. -/
theorem arithmeticPerverseHeartFourier_simple_iff (X : (t).heart.FullSubcategory) :
    Simple ((arithmeticPerverseHeartFourier k m E odd n ι ψ inc B j nt).functor.obj X) ↔ Simple X :=
  simple_obj_iff _ X

end DimensionGrowth.Fourier
