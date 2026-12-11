/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalCoverOpen
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseMiddleWeight
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilHessianTwistsAndCoupledPhases

/-! The geometric boundary input in Deligne (8.10) is independent of the
complex character and the auxiliary prime. Its finite-coefficient direct
images suffice for the original smooth-leading-form estimate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
open DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy DimensionGrowth.PhasePair
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (m d : ℕ)
local notation "S" => (parameterOpen k m d).toScheme
local notation "Y" => universalOpenCoverFamily k m d
local notation "R" => CoeffRing k (m+1) (d+1)
local notation "x" => parameterBasepoint k ((eval (fun _ : AffineTerms (m+1) (d+1) ↦ (0:k))).comp
  (eval (fun _ : Fin (m+1) ↦ (0:R))))

theorem residueFamilyLisse_of_coverStrata (ℓ : ℕ) [Fact ℓ.Prime] (aux : ℓ ≠ ringChar k)
    (strata : SmoothProperStrata (S) (Y)) (θ : AddChar k ℚ_[ℓ]) : residueFamilyLisse k m d ℓ θ := by
  have cop := (Nat.coprime_primes (Fact.out : ℓ.Prime) (CharP.char_is_prime k (ringChar k))).2 aux
  obtain ⟨a,_,ha⟩ := FiniteField.card k (ringChar k)
  have inv : (ℓ^(0+1)).Coprime (ringChar k) := by simpa using cop
  have deg : (Fintype.card k).Coprime (ℓ^(0+1)) := by simpa [ha] using cop.symm.pow_left a
  exact openCompactLisseOfCoverStrata k m d (ℓ^(0+1)) inv deg (phaseResidueCharacter ℓ θ 0)
    parameterSite (x) (affineCompactification (R) (m+1)) strata

theorem phaseGeometricInputs_of_coverStrata (strata : SmoothProperStrata (S) (Y))
    (F : Poly k (m+1)) (ψ : AddChar k ℂ) : phaseGeometricInputs k m d F ψ := by
  obtain ⟨ℓ,_,h,aux,ι,realize⟩ := exists_adicPhaseCoefficients k 0
  let := h
  obtain ⟨θ,eq⟩ := realize ψ
  exact ⟨ℓ,h,aux,ι,θ,eq,residueFamilyLisse_of_coverStrata k m d ℓ aux strata θ,
    originalMiddleWeight_proved k m ℓ θ aux ι F⟩

/-- Only the universal covers in positive dimension at least two and degree
at least three prime to the characteristic remain at the WEIL1 entry. -/
theorem smoothLeadingFormSum_of_coverStrata
    (strata : ∀ (K : Type) [Field K] [Fintype K] (a b : ℕ),
      2 ≤ a+1 → 3 ≤ b+1 → (b+1).Coprime (ringChar K) →
      SmoothProperStrata (parameterOpen K a b).toScheme (universalOpenCoverFamily K a b)) :
    Claim.smoothLeadingFormSum := by
  apply smoothLeadingFormSum_of_remaining
  apply remainingEstimatesOfPhaseGeometry
  constructor
  · intro K _ _ p ψ _ a b c d u l n w _ _
    have cop : Nat.Coprime 3 (ringChar K) :=
      (Nat.coprime_primes (by decide) (CharP.char_is_prime K (ringChar K))).2 p.ne
    exact phaseGeometricInputs_of_coverStrata K 1 2 (strata K 1 2 (by decide) (by decide) cop) _ ψ
  · intro K _ _ m d F ψ _ deg dim degree cop _ _ _ _ _ _
    exact phaseGeometricInputs_of_coverStrata K m d (strata K m d dim (deg ▸ degree) (deg ▸ cop)) F ψ

end DimensionGrowth.WeilDeformation
