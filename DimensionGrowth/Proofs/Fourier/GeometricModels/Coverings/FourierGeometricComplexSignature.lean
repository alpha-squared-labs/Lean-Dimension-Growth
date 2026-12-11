/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricIntegralClasses
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAbsoluteFourier

/-! The complex fields of an étale realization over an odd finite field use
geometric algebraic-coefficient classes on its algebraic closure. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

/-- The four complex fields for one ground field and dimension. -/
structure ComplexOperations (k : Type) [Field k] where
  complex : Type
  perverse : complex → Prop
  simplePerverse : complex → Prop
  fourier : AddChar k ℂ → complex → complex

variable (k : Type) [Field k] [Fintype k] (m : ℕ) (ι : Coeff →+* ℂ)

omit [Fintype k] in
/-- The finite coefficient prime is invertible on the geometric base. -/
theorem geometricCoefficientTwo (odd : ringChar k ≠ 2) : NeZero (2 : Alg k) :=
  ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩

local notation "site" => BigEtaleSite.ofSet (∅ : Set Scheme.{0})
local notation "compact" => (IsCofiltered.nonempty.some : CompactificationOf (Over.mk (fourierVectorBase (Alg k) m)))
/-- The normalized operation uses all positive precisions of a geometric
integral lattice, with its transition maps. -/
def geometricComplexOperations [NeZero (2 : Alg k)] : ComplexOperations k where
  complex := geometricAlgebraicRationalComplex k (Alg k) m ι
  perverse := geometricAlgebraicRationalPerverse k (Alg k) m ι
  simplePerverse := geometricAlgebraicRationalSimplePerverse k (Alg k) m ι
  fourier := geometricIntegralClass k (Alg k) m ι (site) (compact)

local notation "ops" => geometricComplexOperations k m ι

theorem geometricComplexOperations_fourier_iff [NeZero (2 : Alg k)] (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (x : (ops).complex) :
    ((ops).perverse ((ops).fourier ψ x) ↔ (ops).perverse x) ∧
    ((ops).simplePerverse ((ops).fourier ψ x) ↔ (ops).simplePerverse x) := by
  have : Countable (Alg k) := Set.countable_univ_iff.mp
    ((Algebraic.countable k (Alg k)).mono (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x))
  change (geometricAlgebraicRationalPerverse k (Alg k) m ι (geometricIntegralClass k (Alg k) m ι (site) (compact) ψ x) ↔ _) ∧
    (geometricAlgebraicRationalSimplePerverse k (Alg k) m ι (geometricIntegralClass k (Alg k) m ι (site) (compact) ψ x) ↔ _)
  rw [geometricIntegralClass_eq k (Alg k) m ι (site) (compact) ψ odd nt]
  exact geometricAlgebraicRationalFourier_perverse_iff k (Alg k) m ι (site) (compact) ψ odd nt x

variable (seed : EtaleData)

/-- Use the geometric realization on the prime-to-two locus of the
statement. In characteristic two the seed supplies its original signature. -/
def complexOperationsOnField : ComplexOperations k := by
  classical
  exact if odd : ringChar k ≠ 2 then
      letI := geometricCoefficientTwo k odd
      geometricComplexOperations k m ι
    else ⟨seed.complex k m,seed.perverse,seed.simplePerverse,seed.fourier⟩

local notation "onField" => complexOperationsOnField k m ι seed

/-- The shared rank, lissity, spectrum, specialization and curve data can
be equipped with the geometric normalized Fourier operation. -/
def _root_.DimensionGrowth.EtaleData.withGeometricFourier (seed : EtaleData) (ι : Coeff →+* ℂ) : EtaleData :=
  { seed with
    complex := fun k _ _ m ↦ (complexOperationsOnField k m ι seed).complex
    perverse := fun {k} _ _ {m} ↦ (complexOperationsOnField k m ι seed).perverse
    simplePerverse := fun {k} _ _ {m} ↦ (complexOperationsOnField k m ι seed).simplePerverse
    fourier := fun {k} _ _ {m} ↦ (complexOperationsOnField k m ι seed).fourier }

local notation "E" => seed.withGeometricFourier ι

/-- Clause three for the explicit complex fields on the original seed. -/
theorem withGeometricFourier_preserves (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (L : (E).complex k m) :
    ((E).perverse ((E).fourier ψ L) ↔ (E).perverse L) ∧
    ((E).simplePerverse ((E).fourier ψ L) ↔ (E).simplePerverse L) := by
  have := geometricCoefficientTwo k odd
  have h : ∀ x : (onField).complex, ((onField).perverse ((onField).fourier ψ x) ↔ (onField).perverse x) ∧
      ((onField).simplePerverse ((onField).fourier ψ x) ↔ (onField).simplePerverse x) := by
    unfold complexOperationsOnField
    rw [dite_eq_left odd]
    exact geometricComplexOperations_fourier_iff k m ι ψ odd nt
  exact h L

end DimensionGrowth.Fourier
