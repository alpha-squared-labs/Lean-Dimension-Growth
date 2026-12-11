/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityMovingTopComponents
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointProgressionBound
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointSupportDimension
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallBoundaryShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointSplitScalarBound
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusPartitionTrace
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointProgressionBound

/-! Discharge the arithmetic branch of the actual remaining endpoint test
when no component above the cutoff is fixed and the original dimension
exceeds the grid cutoff by at most one. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}
local notation "Ω" => Alg k
local notation "Φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
variable (E : Endpoint k n f t) (h : Vec k n) (pair : Bool) (u : ℕ)

/-- On the original mask of dimension at most d+1, require the actual
Frobenius-fixed minimal primes to have dimension at most d=f+floor(u/2). -/
def fixedComponentsWithinCutoff : Prop :=
  let S := E.originalScalarDomain h pair
  let d := f + u/2
  affineDim S ≤ (d+1 : ℕ) ∧ ∀ J ∈ (vanishingIdeal Ω S).minimalPrimes,
    J.comap (MvPolynomial.map (Φ).symm.toRingHom) = J →
    ringKrullDim (Poly Ω (2+n) ⧸ J) ≤ d

/-- Passage from an integral grid exponent to the exponent of the original
half-integral endpoint cutoff retains the same progression and prefactor. -/
theorem originalProgression_of_integralGrowth (l : Vec k n) (ψ : AddChar k ℂ)
    (growth : PolynomialProgressionBound (E.originalScalarDomain h pair) (E.originalScalarPolynomial h l) ψ
      (residueSize k ^ (f + u/2))) : E.HasProgressionTraceBound ψ h l pair u := by
  let d := f + u/2
  obtain ⟨m,N,D,hm,nn,bound⟩ := growth
  have one : 1 ≤ residueSize k := by change (1:ℝ) ≤ (Fintype.card k:ℝ); exact_mod_cast Fintype.card_pos (α:=k)
  have half : ((u/2:ℕ):ℝ) ≤ (u:ℝ)/2 := (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self u 2)
  have rate : (residueSize k)^d ≤ (residueSize k)^((f:ℝ)+(u:ℝ)/2) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one (by dsimp [d]; push_cast; linarith)
  refine ⟨m,N,D,hm,nn,?_⟩
  intro v hv L _ _ _ _ j deg
  exact (bound v hv L j deg).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans one) _) rate _) nn)

/-- This condition on the geometric components alone gives the progression
of the unmodified original endpoint, including any nonsplit frame. -/
theorem originalProgression_of_movingTopComponents (l : Vec k n) (ψ : AddChar k ℂ)
    (geo : fixedComponentsWithinCutoff E h pair u) : E.HasProgressionTraceBound ψ h l pair u := by
  apply originalProgression_of_integralGrowth
  have stable (g : Ω ≃ₐ[k] Ω) (x : Vec Ω (2+n)) :
      extendVec g.toRingHom x ∈ E.originalScalarDomain h pair ↔ x ∈ E.originalScalarDomain h pair :=
    (E.originalScalarPhase_definedOver h l pair g 0 x).1
  exact polynomialProgression_of_movingTopComponents _ stable (f+u/2) geo.1 geo.2 _ ψ

end DimensionGrowth.EndpointOrthogonality
