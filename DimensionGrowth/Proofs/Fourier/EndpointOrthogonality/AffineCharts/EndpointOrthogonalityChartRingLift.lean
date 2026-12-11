/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeFreeCharts

/-! Universal mapping property of the chart rings, also over nonreduced rings. -/
@[expose] public noncomputable section
namespace DimensionGrowth.EndpointOrthogonality
variable {K : Type} [Field K] {m : ℕ} (C : Chart K m) {T : Type} [CommRing T]

/-- A polynomial homomorphism annihilating the chart equations and inverting
the denominator product factors through the actual affine chart ring. -/
def chartLift (b : Poly K m →+* T) (zero : ∀ p ∈ C.equations, b p = 0)
    (unit : IsUnit (b C.inequations.prod)) : chartRing C →+* T :=
  let q := Ideal.Quotient.lift (chartEquations C) b (fun _ hp ↦
    (show chartEquations C ≤ RingHom.ker b from Ideal.span_le.mpr (fun p hp ↦ zero p hp)) hp)
  IsLocalization.Away.lift (S := chartRing C) (g := q) (Ideal.Quotient.mk (chartEquations C) C.inequations.prod) unit

@[simp] theorem chartLift_chartMap (b : Poly K m →+* T) (zero unit) (p : Poly K m) :
    chartLift C b zero unit (chartMap C p) = b p := by
  unfold chartLift chartMap
  exact IsLocalization.Away.lift_eq (g := Ideal.Quotient.lift (chartEquations C) b _) _ _ (Ideal.Quotient.mk (chartEquations C) p)

/-- Homomorphisms out of a chart are determined on the coordinate polynomials. -/
theorem chartRing_hom_ext {g h : chartRing C →+* T}
    (same : ∀ p, g (chartMap C p) = h (chartMap C p)) : g = h := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (chartEquations C) C.inequations.prod))
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact same p

theorem chartMap_denominator (C : Chart K m) : IsUnit (chartMap C C.inequations.prod) :=
  IsLocalization.Away.algebraMap_isUnit (S := chartRing C) (Ideal.Quotient.mk (chartEquations C) C.inequations.prod)

end DimensionGrowth.EndpointOrthogonality
