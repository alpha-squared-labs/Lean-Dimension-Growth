/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralSignedGraphFamilies

/-! A universal scalar for finite-field characters above one residue prime.
The scalar and all graph coefficients specialize as constants in the
retained geometric coordinates. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
variable {b m : ℕ} (s : IntegralPatternFormat b) (ℓ : ℕ)

abbrev primePhaseCoefficientRing :=
  Polynomial (MvPolynomial (Fin s.1.val × AffineTerms m b) (ZMod ℓ))

/-- The universal integral graph coefficients on the prime fibre with
one extra scalar parameter. -/
def primePhaseCoefficientMap :
    IntegralPatternRing m b s →+* primePhaseCoefficientRing (m := m) s ℓ :=
  Polynomial.C.comp (MvPolynomial.map (Int.castRingHom (ZMod ℓ)))

variable {K : Type} [Field K] [Algebra (ZMod ℓ) K]

/-- Actual graph coefficients and the multiplier in the trace formula
specify a point of the same parameter ring over every field extension. -/
def primePhaseSpecialization (θ : IntegralPatternRing m b s →+* K) (v : K) :
    primePhaseCoefficientRing (m := m) s ℓ →+* K :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap (ZMod ℓ) K) (fun i ↦ θ (X i))) v

theorem primePhaseSpecialization_coefficients (θ : IntegralPatternRing m b s →+* K) (v : K) :
    (primePhaseSpecialization s ℓ θ v).comp (primePhaseCoefficientMap (m := m) s ℓ) = θ := by
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  · intro i
    simp [primePhaseSpecialization,primePhaseCoefficientMap]

theorem primePhaseSpecialization_scalar (θ : IntegralPatternRing m b s →+* K) (v : K) :
    primePhaseSpecialization s ℓ θ v Polynomial.X = v := Polynomial.eval₂_X ..

/-- On the original parameter variables this specialization preserves the
graph projection and has a polynomial degree bound independent of both
the trace multiplier and the extension field. -/
theorem primePhaseSpecialization_parameters (θ : IntegralPatternRing m b s →+* K) (v : K) (p : ℕ) :
    let α := MvPolynomial.map (σ := Fin p) (primePhaseSpecialization s ℓ θ v)
    α.comp (MvPolynomial.map (σ := Fin p) (primePhaseCoefficientMap (m := m) s ℓ)) =
      MvPolynomial.map (σ := Fin p) θ ∧ ∀ q, (α q).totalDegree ≤ q.totalDegree := by
  intro α
  refine ⟨?_,fun q ↦ Finset.sup_le (fun _ j ↦ le_totalDegree (support_map_subset _ q j))⟩
  apply RingHom.ext
  intro q
  change MvPolynomial.map _ (MvPolynomial.map _ q) = _
  rw [MvPolynomial.map_map,primePhaseSpecialization_coefficients]

end DimensionGrowth.Fourier
