/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityInterior

/-! A root of the corrective input phase on the finite reciprocal cover
at fixed frequency minus one. -/
public noncomputable section
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false

variable {A : Type} [CommRing A] (q : ℕ) (hq : 2 ≤ q) (ξ : A)
local notation "B" => AdjoinRoot (infinityFinitePolynomial q ξ (-1 : Aˣ))
local notation "ξB" => algebraMap A (B) ξ
local notation "V" => Localization.Away (ξB)

/-- The interior of the finite reciprocal cover carries an Artin–Schreier
root of the negative reciprocal coordinate. -/
def frequencyShift_coverRoot : {a : (V) // a^q-a = -IsLocalization.Away.invSelf (S := (V)) (ξB)} := by
  let s := (IsLocalization.Away.algebraMap_isUnit (S := (V)) (ξB)).unit
  have hs : (s : (V)) = algebraMap A (V) ξ := by
    rw [IsScalarTower.algebraMap_apply A (B) (V)]
    exact IsUnit.unit_spec _
  let v := infinityFinitePoints q ξ (-1 : Aˣ) (IsScalarTower.toAlgHom A (B) (V))
  let Y := Units.map (algebraMap A (V)).toMonoidHom (-1 : Aˣ)
  let point : {w : InfinityCoverPoint (V) q (s : (V)) // w.y = Y} := hs.symm ▸ v
  let a := infinityInteriorRoots q hq s Y point
  refine ⟨a.val,a.property.trans ?_⟩
  have inv : (↑(s⁻¹) : (V)) = IsLocalization.Away.invSelf (S := (V)) (ξB) := by
    apply s.isUnit.mul_right_inj.mp
    rw [Units.mul_inv]
    exact (IsLocalization.Away.mul_invSelf (S := (V)) (ξB)).symm
  rw [Units.val_mul,inv]
  change _ * algebraMap A (V) (-(1 : A)) = _
  rw [map_neg, map_one, mul_neg, mul_one]
end DimensionGrowth.Fourier
