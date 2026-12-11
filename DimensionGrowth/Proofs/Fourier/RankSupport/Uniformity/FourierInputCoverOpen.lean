/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverFrequency
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftCoordinates
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftCoordinates

/-! The puncture of the shifted frequency chart and its original phase commute
with extension of the input algebra. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (ξ : A)
local notation "Freq" R:arg => Localization.Away (Polynomial.X+1 : Polynomial R)
local notation "ι" R:arg => algebraMap (Polynomial R) (Freq R)
local notation "b" => algebraMap A B
local notation "σ" => frequencyShift_chartMap A B
local notation "ξB" => (b) ξ
local notation "c₀" => algebraMap A (Freq A) ξ
local notation "c₁" => algebraMap B (Freq B) (ξB)
local notation "W₀" => Localization.Away (c₀)
local notation "W₁" => Localization.Away (c₁)
local notation "j₀" => algebraMap (Freq A) (W₀)
local notation "j₁" => algebraMap (Freq B) (W₁)
local notation "y₀" => (j₀) ((ι A) Polynomial.X)
local notation "y₁" => (j₁) ((ι B) Polynomial.X)
local notation "i₀" => frequencyShiftInputMap ξ
local notation "i₁" => frequencyShiftInputMap (ξB)
local notation "u" => IsLocalization.Away.map (Localization.Away ξ) (Localization.Away (ξB)) (b) ξ

private theorem chart_base (a : A) : (σ) (algebraMap A (Freq A) a) = algebraMap B (Freq B) ((b) a) := by
  change (σ) ((ι A) (C a)) = (ι B) (C ((b) a))
  rw [frequencyShift_chartMap_polynomial]; simp

private theorem chart_frequency : (σ) ((ι A) Polynomial.X) = (ι B) Polynomial.X := by
  rw [frequencyShift_chartMap_polynomial]; simp

variable (B) in
/-- The base-change map on the punctured shifted frequency chart. -/
def frequencyShift_chartOpenMap :
    Localization.Away (algebraMap A (Freq A) ξ) →+* Localization.Away (algebraMap B (Freq B) (algebraMap A B ξ)) :=
  IsLocalization.Away.lift (c₀) (g := (j₁).comp (σ)) (by
    rw [RingHom.comp_apply,chart_base]
    exact IsLocalization.Away.algebraMap_isUnit (S := (W₁)) (c₁))
local notation "τ" => frequencyShift_chartOpenMap (B := B) ξ

private theorem open_base (a : (Freq A)) : (τ) ((j₀) a) = (j₁) ((σ) a) := by
  simp [frequencyShift_chartOpenMap,IsLocalization.Away.lift_eq]

/-- Pulling back the puncture on the original frequency chart gives exactly
the puncture on the extended input. -/
theorem frequencyShift_chartOpenSquare :
    IsPullback (Spec.algebraMap (Freq B) (W₁)) (Spec.map (CommRingCat.ofHom (τ)))
      (Spec.map (CommRingCat.ofHom (σ))) (Spec.algebraMap (Freq A) (W₀)) := by
  have : IsLocalization ((Submonoid.powers (c₀)).map (σ)) (W₁) := by
    rw [Submonoid.map_powers,chart_base]
    infer_instance
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization (σ) (τ)
    (RingHom.ext (open_base ξ)) (Submonoid.powers (c₀)))

private theorem open_projection :
    (τ).comp (i₀) = (i₁).comp (u) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ξ)
  apply RingHom.ext
  intro a
  change (τ) ((i₀) (algebraMap A (Localization.Away ξ) a)) =
    (i₁) ((u) (algebraMap A (Localization.Away ξ) a))
  simp only [frequencyShiftInputMap,IsLocalization.Away.map,IsLocalization.map_eq,open_base,chart_base]

/-- Both projections of the punctured chart commute with the given input morphism. -/
theorem frequencyShift_chartOpenProjection :
    Spec.map (CommRingCat.ofHom (τ)) ≫ Spec.map (CommRingCat.ofHom (i₀)) =
    Spec.map (CommRingCat.ofHom (i₁)) ≫ Spec.map (CommRingCat.ofHom (u)) := by
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (open_projection (B := B) ξ)

local notation "x₀" => (i₀) (IsLocalization.Away.invSelf (S := Localization.Away ξ) ξ)
local notation "x₁" => (i₁) (IsLocalization.Away.invSelf (S := Localization.Away (ξB)) (ξB))

/-- Extension of input scalars takes the original phase xy to the original
phase on the covering chart, including when y is zero. -/
theorem frequencyShift_chartOpenPhase : (τ) ((x₀) * (y₀)) = (x₁) * (y₁) := by
  rw [map_mul,open_base,chart_frequency]
  have h := RingHom.congr_fun (open_projection (B := B) ξ) (IsLocalization.Away.invSelf (S := Localization.Away ξ) ξ)
  change (τ) (x₀) = (i₁) ((u) _) at h
  rw [h]
  congr 2
  apply (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ξB)) (ξB)).mul_right_inj.mp
  have hb : (u) (algebraMap A (Localization.Away ξ) ξ) = algebraMap B (Localization.Away (ξB)) (ξB) := by
    simp only [IsLocalization.Away.map,IsLocalization.map_eq]
  rw [IsLocalization.Away.mul_invSelf,← hb,← map_mul,IsLocalization.Away.mul_invSelf,map_one]

/-- The field of definition is fixed on the punctured frequency chart. -/
@[expose] def frequencyShift_chartOpenAlg (k : Type) [CommRing k] [Algebra k A] [Algebra k B] [IsScalarTower k A B] :
    (W₀) →ₐ[k] (W₁) where
  __ := (τ)
  commutes' c := by
    change (τ) (algebraMap k (W₀) c) = algebraMap k (W₁) c
    rw [IsScalarTower.algebraMap_apply k (Freq A) (W₀),IsScalarTower.algebraMap_apply k A (Freq A),
      open_base,chart_base,← IsScalarTower.algebraMap_apply k A B,← IsScalarTower.algebraMap_apply k B (Freq B),
      ← IsScalarTower.algebraMap_apply k (Freq B) (W₁)]

end DimensionGrowth.Fourier
