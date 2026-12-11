/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierReciprocalProjectiveSquare

/-! Coordinate and phase maps on the intersection of the affine plane
and the reciprocal projective-line chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
namespace DimensionGrowth.Fourier
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [CommRing k]
local notation "A" => Polynomial k
local notation "Plane" => Polynomial (Polynomial k)
local notation "ξ" => (X : A)
local notation "r" => algebraMap (A) (Plane) (ξ)
local notation "W" => Localization.Away (r)
local notation "U" => Localization.Away (ξ)
local notation "h" => IsLocalization.Away.map (U) (W) (algebraMap (A) (Plane)) (ξ)
local notation "x₀" => IsLocalization.Away.invSelf (S := (U)) (ξ)
local notation "e₀" => frequencyPlane_overlapRing k
local notation "T" n:arg => (LaurentPolynomial.T n : LaurentPolynomial (A))
local notation "v" => (e₀).toRingHom.comp (LaurentPolynomial.invert.toRingEquiv.toRingHom.comp (Polynomial.toLaurent (R := A)))

private theorem overlap_toLaurent (f : Plane) : (e₀) (Polynomial.toLaurent f) = algebraMap (Plane) (W) (Bivariate.swap f) := by
  rw [← LaurentPolynomial.algebraMap_eq_toLaurent]
  unfold frequencyPlane_overlapRing
  exact IsLocalization.ringEquivOfRingEquiv_eq _ f

private theorem overlap_inverse : (e₀) (T (-1)) = (h) (x₀) := by
  have one : (e₀) (T 1) = (h) (algebraMap (A) (U) (ξ)) := by
    rw [← Polynomial.toLaurent_X,overlap_toLaurent,Bivariate.swap_Y]
    simp only [IsLocalization.Away.map,IsLocalization.map_eq]
    rfl
  apply left_inv_eq_right_inv (a := (e₀) (T 1))
  · rw [← map_mul,← LaurentPolynomial.T_add,neg_add_cancel,LaurentPolynomial.T_zero,map_one]
  · rw [one,← map_mul,IsLocalization.Away.mul_invSelf,map_one]

private theorem finite_coeff (f : A) : (v) (C f) = algebraMap (Plane) (W) (f.map C) := by
  change (e₀) (LaurentPolynomial.invert (Polynomial.toLaurent (C f))) = _
  rw [Polynomial.toLaurent_C,LaurentPolynomial.invert_C,← Polynomial.toLaurent_C,overlap_toLaurent,Bivariate.swap_C]

/-- The ring map from the finite plane to the actual overlap over k. -/
@[expose] def frequencyPlane_finiteAlg : (Plane) →ₐ[k] (W) where
  __ := (v)
  commutes' a := by
    change (v) (C (C a)) = _
    rw [finite_coeff, Polynomial.map_C]
    rfl

/-- The polynomial-ring map gives the map into the finite projective chart. -/
theorem frequencyPlane_finiteAlg_spec : Spec.map (CommRingCat.ofHom (frequencyPlane_finiteAlg k).toRingHom) =
    frequencyPlane_toFinite k := by
  unfold frequencyPlane_toFinite
  change _ = Spec.map _ ≫ Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

local notation "π" => Polynomial.mapRingHom (Polynomial.C : k →+* (A))
local notation "u₀" => Polynomial.eval₂RingHom (algebraMap k (U)) (x₀)

/-- The affine input coordinate restricts on the overlap to the reciprocal
of ξ, with the input projection factoring through its punctured line. -/
theorem frequencyPlane_finiteInput : (frequencyPlane_finiteAlg k).toRingHom.comp (π) = (h).comp (u₀) := by
  apply Polynomial.ringHom_ext
  · intro a
    change (v) ((C a).map C) = _
    rw [Polynomial.map_C,finite_coeff,Polynomial.map_C]
    change _ = (h) (Polynomial.eval₂ (algebraMap k (U)) (x₀) (C a))
    rw [Polynomial.eval₂_C,IsScalarTower.algebraMap_apply k (A) (U)]
    simp only [IsLocalization.Away.map,IsLocalization.map_eq]
    rfl
  · change (v) (Polynomial.map C (X : A)) = _
    rw [Polynomial.map_X]
    change (e₀) (LaurentPolynomial.invert (Polynomial.toLaurent (X : Plane))) = (h) (Polynomial.eval₂ _ _ (X : A))
    rw [Polynomial.toLaurent_X,LaurentPolynomial.invert_T,Polynomial.eval₂_X,overlap_inverse]

/-- The pairing xy on the original finite plane restricts to y/ξ. -/
theorem frequencyPlane_finitePhase : (frequencyPlane_finiteAlg k) ((X : Plane) * C (X : A)) =
    (h) (x₀) * algebraMap (Plane) (W) (X : Plane) := by
  change (v) (_ * _) = _
  rw [map_mul,finite_coeff,Polynomial.map_X]
  change (e₀) (LaurentPolynomial.invert (Polynomial.toLaurent (X : Plane))) * _ = _
  rw [Polynomial.toLaurent_X,LaurentPolynomial.invert_T,overlap_inverse]

end DimensionGrowth.Fourier
