/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityChart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Localization.Away.Basic

/-! The smooth and purely inseparable maps on the reciprocal chart of
Katz–Laumon, Theorem 2.4.1, p. 159. Over ξ the rescaled frequency z is
invertible, and its coordinate ring inverts z(z^(q-1) - ξ^(q-1)). -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
variable {A : Type} [CommRing A] (n : ℕ) (ξ : A)

/-- The principal open in the affine frequency line for the rescaled variable z. -/
abbrev infinityOpenPolynomial := (X : Polynomial A) * (X^(n-1) - C (ξ^(n-1)))
abbrev InfinitySmoothRing := Localization.Away (infinityOpenPolynomial n ξ)
local notation "smoothRing" => InfinitySmoothRing n ξ
local notation "ι" => algebraMap (Polynomial A) (smoothRing)

/-- The rescaled frequency is a unit on the smooth chart. -/
@[expose] def infinityFrequencyUnit : (smoothRing)ˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := (smoothRing)) (x := infinityOpenPolynomial n ξ)
    (dvd_mul_right _ _) : IsUnit ((ι) X)).unit

/-- The coordinate s in ξ = s z. -/
@[expose] def infinityRootParameter : smoothRing := algebraMap A (smoothRing) ξ * ↑((infinityFrequencyUnit n ξ)⁻¹)

abbrev InfinityCoverRing := AdjoinRoot ((X : Polynomial (smoothRing))^n - C (infinityRootParameter n ξ))

/-- The second arrow in the factorization is smooth. -/
theorem infinityProjection_smooth : Smooth (Spec.algebraMap A (smoothRing)) := by
  have : Algebra.Smooth (Polynomial A) (smoothRing) := Algebra.Smooth.of_isLocalization_Away (infinityOpenPolynomial n ξ)
  have : Algebra.Smooth A (Polynomial A) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth A (smoothRing) := Algebra.Smooth.comp A (Polynomial A) (smoothRing)
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr this)

variable (p e : ℕ) [Fact p.Prime] [CharP A p]

/-- The first arrow on the rescaled chart is a universal homeomorphism. -/
theorem infinityProjection_radicial [IsDomain A] (hq : 2 ≤ p^e) :
    UniversalHomeomorphism (Spec.algebraMap (InfinitySmoothRing (p^e) ξ) (InfinityCoverRing (p^e) ξ)) := by
  let d := infinityOpenPolynomial (p^e) ξ
  let S₀ := InfinitySmoothRing (p^e) ξ
  have hn : 0 < p^e-1 := by omega
  have nonzero : d ≠ 0 := mul_ne_zero X_ne_zero (monic_X_pow_sub_C _ hn.ne').ne_zero
  have : IsDomain S₀ := Localization.Away.isDomain nonzero
  have : CharP S₀ p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap A S₀) (CharP.cast_eq_zero A p))
  exact infinityRoot_universalHomeomorphism (A := S₀) p e (infinityRootParameter (p^e) ξ)

end DimensionGrowth.Fourier
