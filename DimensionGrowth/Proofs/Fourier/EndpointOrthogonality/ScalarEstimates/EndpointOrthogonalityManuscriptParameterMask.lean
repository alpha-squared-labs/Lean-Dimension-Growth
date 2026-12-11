/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityLocallyClosedParameterChart
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityMaskedChartShift

/-! One open of the reduced closure of the permissible zero-section parameters cuts out both the
free-coordinate family and its residual incidence. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
local notation "Ω" => Alg k
local notation "slopes" => E.freeCoefficientPolynomial h l
local notation "domain₀" => E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair

/-- One chart and one scheme open represent both endpoint domains on geometric points. The ambient
equations generate the vanishing ideal of the parameter support, including the empty mask. -/
theorem parameterMask_of_locallyClosed (mask : LocallyClosedMask E.openSet) :
    ∃ (D : Chart Ω (t+2)) (O : (Spec (.of (chartRing D))).Opens), D.inequations = [] ∧
      chartEquations D = vanishingIdeal Ω domain₀ ∧
      (∀ (a : Vec Ω f) z, E.scalarLift a z ∈ E.originalScalarDomain h pair ↔ z ∈ chartOpenPoints D O) ∧
      (∀ z, z ∈ (E.reduced h l pair).domain 0 ↔
        z ∈ chartOpenPoints (incidenceChart D (slopes)) (affineIncidenceParameterInclusion D (slopes) ⁻¹ᵁ O)) := by
  obtain ⟨X,Y,hX,hY,eq⟩ := E.originalScalarDomain_locallyClosed h pair mask
  let g := E.scalarZeroSection
  have pre {A : Set (Vec Ω (2+n))} (hA : algebraicSet A) : algebraicSet (g ⁻¹' A) := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (zeroLocus_vanishingIdeal_le _)
    change g z ∈ A
    rw [←hA]
    intro p hp
    exact (eval_linearPullback g z p).symm.trans (hz (linearPullback g p)
      (fun y hy ↦ (eval_linearPullback g y p).trans (hp (g y) hy)))
  have eqBase : domain₀ = (g ⁻¹' X) \ (g ⁻¹' Y) := congrArg (fun P ↦ g ⁻¹' P) eq
  obtain ⟨D,O,noDen,ideal,points⟩ := locallyClosedParameterChart (pre hX) (pre hY) eqBase
  have orig (a : Vec Ω f) (z : Vec Ω (t+2)) :
      E.scalarLift a z ∈ E.originalScalarDomain h pair ↔ z ∈ chartOpenPoints D O := by
    rw [points]
    exact (E.scalarLift_domain h l pair a z).trans (E.scalarLift_domain h l pair 0 z).symm
  refine ⟨D,O,noDen,ideal,orig,fun z ↦ ?_⟩
  rw [E.reduced_domain_coefficient,incidenceOpenPoints]
  change (E.scalarLift 0 z ∈ E.originalScalarDomain h pair ∧ E.freeCoefficient h l z = 0) ↔ _
  rw [orig]
  simp only [funext_iff,Pi.zero_apply,E.freeCoefficientPolynomial_eval]

theorem manuscriptParameterMask (mask : algebraicSet E.openSetᶜ) :
    ∃ (D : Chart Ω (t+2)) (O : (Spec (.of (chartRing D))).Opens), D.inequations = [] ∧
      chartEquations D = vanishingIdeal Ω domain₀ ∧
      (∀ (a : Vec Ω f) z, E.scalarLift a z ∈ E.originalScalarDomain h pair ↔ z ∈ chartOpenPoints D O) ∧
      (∀ z, z ∈ (E.reduced h l pair).domain 0 ↔
        z ∈ chartOpenPoints (incidenceChart D (slopes)) (affineIncidenceParameterInclusion D (slopes) ⁻¹ᵁ O)) :=
  E.parameterMask_of_locallyClosed h l pair (locallyClosedMask_of_open mask)

end DimensionGrowth.Endpoint
