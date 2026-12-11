/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialLineCoordinates
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularCoverTransfer
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Cartesianity of the degree-two cover on the original spatial ratio open.
The source may be written in any ring coordinates, including the singular frame. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom φ)

private theorem polynomialSquare {A W O V : Type} [CommRing A] [CommRing W] [CommRing O] [CommRing V]
    [Algebra A W] (m : ℕ) (e : O ≃+* Poly A m) (g : Poly W m ≃+* V) :
    IsPullback (sp (g.toRingHom.comp C))
      (sp (g.toRingHom.comp ((MvPolynomial.map (algebraMap A W)).comp e.toRingHom)))
      (Spec.algebraMap A W) (sp (e.symm.toRingHom.comp C)) := by
  let : Algebra (Poly A m) (Poly W m) := MvPolynomial.algebraMvPolynomial
  have sq := CommRingCat.isPushout_of_isPushout A W (Poly A m) (Poly W m)
  apply isPullback_SpecMap_of_isPushout
  apply sq.of_iso (.refl _) (.refl _) e.symm.toCommRingCatIso g.toCommRingCatIso
  · simp
  · rfl
  · rfl
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change g (MvPolynomial.map (algebraMap A W) a) = g (MvPolynomial.map (algebraMap A W) (e (e.symm a)))
    rw [e.apply_symm_apply]

variable {K : Type} [Field K] (U : K) (u : U ≠ 0) (m : ℕ)
local notation "A" => RatioChart.Chart (denom U false)
local notation "W" => KummerSign.Cover ((singularConicRadicand U u):(A))
local notation "D" => spatialRatioDenominator K m
local notation "O" => Localization.Away (D)
local notation "coords" => Fin.lastCases (motive:=fun _ : Fin (m+1) ↦ Poly (A) m)
  (C (chartT U false)) (fun i : Fin m ↦ X i)

/-- The actual localized ratio graph admits the original degree-two cover after
any polynomial coordinates on the covering space. The same equivalence also
specifies the value of every original numerator and denominator. -/
theorem spatialRatio_coverSquare :
    ∃ e : (O) ≃ₐ[K] Poly (A) m,
      (∀ F : Poly K (m+1), e (algebraMap (Poly K (m+1)) (O) F) = aeval (coords) F) ∧
      ∀ (V : Type) [CommRing V] (g : Poly (W) m ≃+* V),
        IsPullback (sp (g.toRingHom.comp C))
          (sp (g.toRingHom.comp ((MvPolynomial.map (algebraMap (A) (W))).comp e.toRingHom)))
          (Spec.algebraMap (A) (W)) (sp (e.symm.toRingHom.comp C)) := by
  obtain ⟨e,coords_eq⟩ := spatialRatio_lineCoordinates U m
  exact ⟨e,coords_eq,fun V _ g ↦ polynomialSquare m e.toRingEquiv g⟩

end DimensionGrowth.CubicRatio
