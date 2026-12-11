/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedLineSections
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCurveComponent

/-! Generic points of actual parallel line sections of a marked projection.
The coordinate of the original phase in every residue field is the parameter
of the line. Compact cohomology on an integral curve chart therefore has a
uniform vanishing bound for all nontrivial additive characters. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped Classical TensorProduct
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist

/-- Fix the other coordinates of affine space and leave the marked one free. -/
def phaseAxisMap {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {e : ℕ} (t : Fin e) (c : Fin e → Ω) :
    Poly K e →+* Polynomial Ω :=
  eval₂Hom (Polynomial.C.comp (algebraMap K Ω)) (fun i ↦ if i = t then Polynomial.X else Polynomial.C (c i))

@[simp] theorem phaseAxisMap_marked {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {e : ℕ} (t : Fin e) (c : Fin e → Ω) :
    phaseAxisMap (K := K) t c (X t) = Polynomial.X := by simp [phaseAxisMap]

/-- A line not contained in the deleted hypersurface has a generic point in D(g). -/
def phaseAxisGeneric {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {e : ℕ} (t : Fin e) (c : Fin e → Ω)
    (g : Poly K e) (live : phaseAxisMap t c g ≠ 0) : Localization.Away g →+* RatFunc Ω :=
  IsLocalization.Away.lift g (g := (algebraMap (Polynomial Ω) (RatFunc Ω)).comp (phaseAxisMap t c))
    (by change IsUnit (algebraMap (Polynomial Ω) (RatFunc Ω) (phaseAxisMap t c g));
        exact ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω))).mpr live).isUnit)

/-- At each prime of the full generic line fibre, the image of the source
phase agrees with the line coordinate in the actual residue field. -/
theorem phaseAxis_genericPrime_value {K Ω A : Type} [Field K] [Field Ω] [Algebra K Ω] [CommRing A] [Algebra K A]
    {e : ℕ} (y : Fin e → A) (t : Fin e) (c : Fin e → Ω) (g : Poly K e) (live : phaseAxisMap t c g ≠ 0) :
    let φ := (aeval (R := K) y).toRingHom
    let R := Localization.Away g
    let B := Localization.Away (φ g)
    letI := (IsLocalization.Away.map R B φ g).toAlgebra
    letI := (phaseAxisGeneric t c g live).toAlgebra
    ∀ Q : PrimeSpectrum (RatFunc Ω ⊗[R] B),
      algebraMap _ Q.asIdeal.ResidueField (Algebra.TensorProduct.includeRight (R := R) (A := RatFunc Ω)
        (algebraMap A B (y t))) = algebraMap (RatFunc Ω) Q.asIdeal.ResidueField RatFunc.X := by
  let φ := (aeval (R := K) y).toRingHom
  let R := Localization.Away g
  let B := Localization.Away (φ g)
  let f := IsLocalization.Away.map R B φ g
  let u := phaseAxisGeneric t c g live
  let := f.toAlgebra
  let := u.toAlgebra
  dsimp only
  intro Q
  let v := algebraMap (Poly K e) R (X t)
  have lhs : algebraMap R B v = algebraMap A B (y t) := by
    change f (algebraMap (Poly K e) R (X t)) = _
    simp [f,IsLocalization.Away.map,IsLocalization.map_eq,φ]
  have rhs : algebraMap R (RatFunc Ω) v = RatFunc.X := by
    change u (algebraMap (Poly K e) R (X t)) = _
    unfold u phaseAxisGeneric
    rw [IsLocalization.Away.lift_eq]
    simp
  rw [← lhs,AlgHom.commutes,IsScalarTower.algebraMap_apply R (RatFunc Ω) (RatFunc Ω ⊗[R] B),rhs,
    ← IsScalarTower.algebraMap_apply]

end DimensionGrowth
