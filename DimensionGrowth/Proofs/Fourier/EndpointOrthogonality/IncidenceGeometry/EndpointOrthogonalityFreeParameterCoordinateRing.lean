/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityLocallyClosedParameterChart
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeEndpointPhase

/-! Coordinate rings of reduced parameter closures and their free affine
spaces. Vanishing is tested on geometric points of the actual open mask. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
variable {K : Type} [Field K] {m : ℕ} (D : Chart K m) (S : Set (Vec K m))
    (den : D.inequations = []) (eq : chartEquations D = vanishingIdeal K S)
set_option maxHeartbeats 800000

/-- The chart with all equations of the actual support and no denominator
has precisely the original reduced coordinate ring. -/
def reducedParameterRing : chartRing D ≃+* fourierComponentRing S := by
  let Q := Poly K m ⧸ chartEquations D
  let x : Q := Ideal.Quotient.mk (chartEquations D) D.inequations.prod
  have hx : IsUnit x := by
    change IsUnit (Ideal.Quotient.mk (chartEquations D) D.inequations.prod)
    rw [den,List.prod_nil,map_one]
    exact isUnit_one
  let e := IsLocalization.atUnits Q (Submonoid.powers x) (S := chartRing D)
    (Submonoid.powers_le.mpr hx)
  exact e.symm.toRingEquiv.trans (Ideal.quotEquivOfEq eq)

theorem reducedParameterRing_chartMap (p : Poly K m) :
    reducedParameterRing D S den eq (chartMap D p) = Ideal.Quotient.mk (vanishingIdeal K S) p := by
  unfold reducedParameterRing
  change (Ideal.quotEquivOfEq eq) ((IsLocalization.atUnits _ _ _).symm
    (algebraMap _ (chartRing D) (Ideal.Quotient.mk (chartEquations D) p))) = _
  rw [AlgEquiv.commutes,Algebra.algebraMap_self_apply,Ideal.quotEquivOfEq_mk]

variable [Infinite K] {f : ℕ}
/-- Reducing the coefficients of a free polynomial modulo the vanishing
ideal of the parameter support kills exactly the polynomials vanishing at
all free coordinates over each parameter point. -/
theorem freePolynomial_zero_iff (P : Poly (Poly K m) f) :
    MvPolynomial.map (Ideal.Quotient.mk (vanishingIdeal K S)) P = 0 ↔
      ∀ z ∈ S, ∀ a : Vec K f, eval₂ (eval z) a P = 0 := by
  constructor
  · intro h z hz a
    have atCoeff (u : Fin f →₀ ℕ) : P.coeff u ∈ vanishingIdeal K S := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa [coeff_map] using congrArg (fun P : Poly (fourierComponentRing S) f ↦ P.coeff u) h
    have zero : MvPolynomial.map (eval z) P = 0 := by
      ext u
      rw [coeff_map]
      change _ = 0
      exact atCoeff u z hz
    rw [eval₂_eq_eval_map,zero,map_zero]
  · intro h
    ext u
    rw [coeff_map]
    change _ = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro z hz
    have zero : MvPolynomial.map (eval z) P = 0 := MvPolynomial.funext (fun a ↦ by rw [eval_map,map_zero]; exact h z hz a)
    simpa [coeff_map] using congrArg (fun Q : Poly K f ↦ Q.coeff u) zero

end DimensionGrowth.EndpointOrthogonality
