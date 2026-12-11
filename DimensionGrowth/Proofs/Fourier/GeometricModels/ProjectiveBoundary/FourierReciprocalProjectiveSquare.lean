/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneComplement
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveLineProperThird
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineRigidityOverRing

/-! The Cartesian overlap of the affine Fourier plane and the reciprocal
chart of the projective line over the frequency line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [CommRing k]
local notation "A" => Polynomial k
local notation "S" => Polynomial (Polynomial k)
local notation "r" => algebraMap (A) (S) (X : A)
local notation "W" => Localization.Away (r)
local notation "j" => Spec.algebraMap (S) (W)
local notation "xC" => projectiveLineXChart (A)
local notation "yC" => projectiveLineYChart (A)
local notation "u" => projectiveLinePuncturedChart (A)
local notation "I" => projectiveLineInversionIso (A)
/-- Exchange the input and frequency coordinates over any parameter ring. -/
@[expose] def frequencyPlane_chartSwap : Spec (.of (S)) ≅ Spec (.of (S)) :=
  Scheme.Spec.mapIso (Bivariate.swap (R := k)).toRingEquiv.toCommRingCatIso.op

local notation "swap" => frequencyPlane_chartSwap k
local notation "b" => (swap).hom ≫ (yC)
local notation "V" => LaurentPolynomial (A)

/-- Exchange the two polynomial coordinates and localize the reciprocal variable. -/
@[expose] def frequencyPlane_overlapRing : (V) ≃+* (W) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (X : S)) (T := Submonoid.powers (r))
    (V) (W) (Bivariate.swap (R := k)).toRingEquiv (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers Bivariate.swap_Y)

/-- The localized reciprocal chart in the Laurent coordinates of the gluing. -/
@[expose] def frequencyPlane_overlapIso : Spec (.of (W)) ≅ Spec (.of (V)) :=
  Scheme.Spec.mapIso (frequencyPlane_overlapRing k).toCommRingCatIso.op

private theorem overlap_back : (frequencyPlane_overlapIso k).hom ≫ (u) = (j) ≫ (swap).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  change frequencyPlane_overlapRing k (Polynomial.toLaurent f) = algebraMap (S) (W) (Bivariate.swap f)
  rw [← LaurentPolynomial.algebraMap_eq_toLaurent]
  unfold frequencyPlane_overlapRing
  exact IsLocalization.ringEquivOfRingEquiv_eq _ f

/-- From the localized reciprocal plane to the original affine plane, use
the actual inversion in the gluing of the projective line. -/
@[expose] def frequencyPlane_toFinite : Spec (.of (W)) ⟶ Spec (.of (S)) :=
  (frequencyPlane_overlapIso k).hom ≫ (I).inv ≫ (u)

private theorem gluing_overlap : IsPullback ((I).inv ≫ (u)) (u) (xC) (yC) := by
  rw [projectiveLineInversionIso_inv_comp_puncturedChart]
  exact (isPullback_projectiveLineCharts' (A)).flip

/-- The original affine plane meets the reciprocal chart in precisely the
principal open used in the finite-frequency boundary calculation. -/
theorem frequencyPlane_projectiveSquare : IsPullback (frequencyPlane_toFinite k) (j) (xC) (b) := by
  apply IsOpenImmersion.isPullback
  · rw [← Category.assoc, ← overlap_back, Category.assoc, (gluing_overlap k).w.symm]
    simp [frequencyPlane_toFinite]
  · ext z
    change (yC) ((swap).hom z) ∈ Set.range (xC) ↔ z ∈ Set.range (PrimeSpectrum.comap (algebraMap (S) (W)))
    rw [projectiveLineYChart_mem_range_XChart_iff,PrimeSpectrum.localization_away_comap_range (W) (r)]
    change (Bivariate.swap (R := k)) (X : S) ∉ z.asIdeal ↔ _
    rw [Bivariate.swap_Y]
    rfl

/-- The zero section of the reciprocal coordinate in the boundary calculation
is the section at infinity in the projective compactification. -/
theorem frequencyPlane_projectiveSection : frequencyPlane_infinity k ≫ (b) =
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A))) ≫ (yC) := by
  rw [← Category.assoc]
  congr 1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro t
    change (Polynomial.mapRingHom (Polynomial.evalRingHom (0:k))) ((Bivariate.swap (R := k)) (C t)) = _
    rw [Bivariate.swap_C]
    change (t.map C).map (evalRingHom (0:k)) = (C t).eval 0
    rw [Polynomial.map_map]
    rw [show (evalRingHom (0:k)).comp C = RingHom.id k from RingHom.ext fun z => eval_C, Polynomial.map_id]
    simp
  · change (Polynomial.mapRingHom (Polynomial.evalRingHom (0:k))) ((Bivariate.swap (R := k)) (X:S)) = _
    rw [Bivariate.swap_Y]
    simp

end DimensionGrowth.Fourier
