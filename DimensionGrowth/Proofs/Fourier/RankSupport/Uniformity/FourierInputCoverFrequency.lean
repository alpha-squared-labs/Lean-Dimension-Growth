/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseChartSquare
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseChartSquare
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-! Base change of the finite corrective input cover to the shifted frequency open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
local notation "Freq" R:arg => Localization.Away (Polynomial.X+1 : Polynomial R)
local notation "ι" R:arg => algebraMap (Polynomial R) (Freq R)
local notation "φ" => Polynomial.mapRingHom (algebraMap A B)
local notation "Y" R:arg => (Polynomial.X+1 : Polynomial R)

private theorem mapDenominator : (φ) (Y A) = (Y B) := by simp

/-- The map between the two frequency charts induced by extension of input scalars. -/
def frequencyShift_chartMap :
    Localization.Away (Polynomial.X+1 : Polynomial A) →+* Localization.Away (Polynomial.X+1 : Polynomial B) :=
  IsLocalization.Away.lift (Y A) (g := (ι B).comp (φ)) (by
    rw [RingHom.comp_apply,mapDenominator]
    exact IsLocalization.Away.algebraMap_isUnit (S := (Freq B)) (Y B))

local notation "σ" => frequencyShift_chartMap A B

/-- Extension of input coefficients on the polynomial part of the frequency chart. -/
theorem frequencyShift_chartMap_polynomial (p : Polynomial A) :
    (σ) ((ι A) p) = (ι B) ((φ) p) := by
  simp [frequencyShift_chartMap,IsLocalization.Away.lift_eq]

/-- The shifted frequency chart is Cartesian over every extension of the input ring. -/
theorem frequencyShift_chartSquare :
    IsPullback (Spec.algebraMap B (Freq B)) (Spec.map (CommRingCat.ofHom (σ)))
      (Spec.algebraMap A B) (Spec.algebraMap A (Freq A)) := by
  have loc : IsLocalization ((Submonoid.powers (Y A)).map (φ)) (Freq B) := by
    rw [Submonoid.map_powers,mapDenominator]
    infer_instance
  have comp : (σ).comp (ι A) = (ι B).comp (φ) := by
    apply RingHom.ext
    intro p
    simp only [frequencyShift_chartMap, RingHom.comp_apply, IsLocalization.Away.lift_eq]
  have upper := CommRingCat.isPushout_of_isPushout A B (Polynomial A) (Polynomial B)
  have lower := CommRingCat.isPushout_of_isLocalization (φ) (σ) comp (Submonoid.powers (Y A))
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (upper.paste_vert lower)

variable {A} (q : ℕ) (ξ : A)
local notation "P" => infinityFinitePolynomial q ξ (-1 : Aˣ)
local notation "T" => AdjoinRoot (P)
local notation "ξ₁" => algebraMap A (Freq A) ξ
local notation "P₁" => infinityFinitePolynomial q (ξ₁) (-1 : (Freq A)ˣ)
local notation "T₁" => AdjoinRoot (P₁)
local notation "f" => algebraMap A (Freq A)

private theorem mappedPolynomial : (P).map (f) = (P₁) := by
  have n₀ : (↑((-1 : Aˣ)⁻¹) : A) = -1 := rfl
  have n₁ : (↑((-1 : (Freq A)ˣ)⁻¹) : (Freq A)) = -1 := rfl
  simp only [infinityFinitePolynomial, n₀, n₁, Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_mul,Polynomial.map_one,Polynomial.map_C,map_mul,map_neg,map_one,Polynomial.map_neg]

/-- Extension of the reciprocal polynomial cover along the shifted frequency chart. -/
def frequencyShift_coverBaseMap : (T) →+* (T₁) :=
  AdjoinRoot.map (f) (P) (P₁) (dvd_of_eq (mappedPolynomial q ξ).symm)
local notation "u" => frequencyShift_coverBaseMap q ξ
local notation "π₁" => Spec.algebraMap (Freq A) (T₁)

theorem frequencyShift_coverBaseSquare : IsPullback (Spec.map (CommRingCat.ofHom (u))) (π₁)
    (Spec.algebraMap A (T)) (Spec.algebraMap A (Freq A)) :=
  rootSquare (P) (P₁) (mappedPolynomial q ξ)

/-- Computing the fixed-frequency cover after extending the input or extending
the shifted frequency chart after computing the cover gives isomorphic schemes. -/
@[expose] def frequencyShift_coverChartIso : Spec (.of (Freq (T))) ≅ Spec (.of (T₁)) :=
  (frequencyShift_chartSquare A (T)).isoIsPullback _ _ (frequencyShift_coverBaseSquare q ξ)

/-- The two presentations have the same projection to the shifted frequency chart. -/
theorem frequencyShift_coverChartIso_over :
    (frequencyShift_coverChartIso q ξ).hom ≫ (π₁) = Spec.map (CommRingCat.ofHom (frequencyShift_chartMap A (T))) :=
  (frequencyShift_chartSquare A (T)).isoIsPullback_hom_snd _ _ (frequencyShift_coverBaseSquare q ξ)

/-- The two presentations have the same projection to the compactified input cover. -/
theorem frequencyShift_coverChartIso_input :
    (frequencyShift_coverChartIso q ξ).hom ≫ Spec.map (CommRingCat.ofHom (u)) = Spec.algebraMap (T) (Freq (T)) :=
  (frequencyShift_chartSquare A (T)).isoIsPullback_hom_fst _ _ (frequencyShift_coverBaseSquare q ξ)

end DimensionGrowth.Fourier
