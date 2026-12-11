/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftPuncture
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhasePunctureDeck
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhasePunctureDeck

/-! The frequency translation fixes the input projection and sends the
invertible-frequency phase to the polynomial expression x(y+1). -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] (ξ : A)
local notation "R₀" => InfinityFrequencyRing A
local notation "R₁" => Localization.Away (Polynomial.X + 1 : Polynomial A)
local notation "W₀" => Localization.Away (algebraMap A (R₀) ξ)
local notation "W₁" => Localization.Away (algebraMap A (R₁) ξ)
local notation "U₀" => Localization.Away ξ
local notation "σ" => frequencyShiftPuncture ξ

/-- The affine map from the shifted puncture to the input puncture. -/
def frequencyShiftInputMap : (U₀) →+* (W₁) := IsLocalization.Away.map (U₀) (W₁) (algebraMap A (R₁)) ξ

private theorem shiftBase (a : A) : (σ) (algebraMap A (W₀) a) = algebraMap A (W₁) a := by
  rw [IsScalarTower.algebraMap_apply A (R₀) (W₀),frequencyShiftPuncture_base,frequencyShiftChart_base,
    ← IsScalarTower.algebraMap_apply]

/-- The field of constants is fixed on the shifted puncture. -/
@[expose] def frequencyShiftPunctureAlg (k : Type) [CommRing k] [Algebra k A] : (W₀) →ₐ[k] (W₁) where
  __ := (σ).toRingHom
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k A (W₀), IsScalarTower.algebraMap_apply k A (W₁)]
    exact shiftBase ξ (algebraMap k A c)

private theorem inputComp :
    (σ).toRingHom.comp (IsLocalization.Away.map (U₀) (W₀) (algebraMap A (R₀)) ξ) = frequencyShiftInputMap ξ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ξ)
  ext a
  change (σ) ((IsLocalization.Away.map (U₀) (W₀) (algebraMap A (R₀)) ξ) (algebraMap A (U₀) a)) =
    (IsLocalization.Away.map (U₀) (W₁) (algebraMap A (R₁)) ξ) (algebraMap A (U₀) a)
  simp only [IsLocalization.Away.map,IsLocalization.map_eq]
  rw [frequencyShiftPuncture_base,frequencyShiftChart_base]

/-- The coordinate change commutes with the projection to the input. -/
theorem frequencyShift_inputProjection :
    Spec.map (CommRingCat.ofHom (σ).toRingHom) ≫ phasePunctureProjection ξ =
      Spec.map (CommRingCat.ofHom (frequencyShiftInputMap ξ)) := by
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (IsLocalization.Away.map (U₀) (W₀) (algebraMap A (R₀)) ξ)) = _
  rw [← Spec.map_comp]
  exact congrArg (fun f : (U₀) →+* (W₁) => Spec.map (CommRingCat.ofHom f)) (inputComp ξ)

local notation "u" => (IsLocalization.Away.algebraMap_isUnit (S := (W₀)) (algebraMap A (R₀) ξ)).unit
local notation "y" => Units.map (algebraMap (R₀) (W₀)).toMonoidHom (infinityOrdinaryFrequency A)
local notation "newY" => algebraMap (R₁) (W₁) (algebraMap (Polynomial A) (R₁) Polynomial.X)
local notation "newX" => frequencyShiftInputMap ξ (IsLocalization.Away.invSelf (S := (U₀)) ξ)

private theorem coord : (σ) ((y) : (W₀)) = (newY) + 1 := by
  change (σ) (algebraMap (R₀) (W₀) (infinityOrdinaryFrequency A : (R₀))) = _
  rw [frequencyShiftPuncture_base]
  have hy : (infinityOrdinaryFrequency A : (R₀)) = algebraMap (Polynomial A) (R₀) Polynomial.X :=
    (IsLocalization.Away.algebraMap_isUnit (S := (R₀)) (Polynomial.X : Polynomial A)).unit_spec
  rw [hy,frequencyShiftChart_polynomial]
  simp [Polynomial.algEquivAevalXAddC_apply]

private theorem reciprocal : (σ) ((u)⁻¹ : (W₀)ˣ) = (newX) := by
  let w := Units.map (σ).toMonoidHom (u)
  have hu : (w : (W₁)) = frequencyShiftInputMap ξ (algebraMap A (U₀) ξ) := by
    change (σ) ((u) : (W₀)) = _
    rw [(IsLocalization.Away.algebraMap_isUnit (S := (W₀)) (algebraMap A (R₀) ξ)).unit_spec,frequencyShiftPuncture_base,frequencyShiftChart_base]
    simp only [frequencyShiftInputMap, IsLocalization.Away.map, IsLocalization.map_eq]
  apply w.isUnit.mul_right_inj.mp
  change (↑w : (W₁)) * ↑(w⁻¹) = (↑w : (W₁)) * (newX)
  rw [Units.mul_inv,hu,← map_mul,IsLocalization.Away.mul_invSelf,map_one]

/-- The original invertible-frequency phase becomes x(y+1), with x
pulled back from the punctured input. -/
theorem frequencyShift_phaseValue :
    (σ) (((u)⁻¹ * (y) : (W₀)ˣ) : (W₀)) = (newX) * ((newY) + 1) := by
  rw [Units.val_mul,map_mul,coord,reciprocal]

end DimensionGrowth.Fourier
