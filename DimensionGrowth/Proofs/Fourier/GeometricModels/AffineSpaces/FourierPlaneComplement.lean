/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneBoundaryRestriction

/-! The closed frequency section is exactly the complement of the reciprocal puncture. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The reciprocal-coordinate puncture and the zero section of the affine
frequency plane have complementary underlying spaces over any ring. -/
theorem frequencyPlane_complement (k : Type) [CommRing k] :
    Set.range (Spec.algebraMap (Polynomial (Polynomial k)) (Localization.Away
      (algebraMap (Polynomial k) (Polynomial (Polynomial k)) Polynomial.X))).base =
      (Set.range (frequencyPlane_infinity k).base)ᶜ := by
  let f := Polynomial.evalRingHom (0 : k)
  let φ := Polynomial.mapRingHom f
  let c : Polynomial (Polynomial k) := Polynomial.C Polynomial.X
  change Set.range (PrimeSpectrum.comap (algebraMap _ (Localization.Away c))) = (Set.range (PrimeSpectrum.comap φ))ᶜ
  have surj : Function.Surjective φ := Polynomial.map_surjective f (fun x => ⟨Polynomial.C x, by simp [f]⟩)
  have ker : RingHom.ker φ = Ideal.span {c} := by
    ext P
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
    change (∀ n, (P.map f).coeff n = (0 : Polynomial k).coeff n) ↔ Polynomial.C Polynomial.X ∣ P
    simp [Polynomial.C_dvd_iff_dvd_coeff, Polynomial.X_dvd_iff, Polynomial.coeff_map, f, Polynomial.coeff_zero_eq_eval_zero]
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away c) c, range_comap_of_surjective _ _ surj,
    ker, PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]

end DimensionGrowth.Fourier
