/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCurveAdic
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! Top support on one-dimensional Fourier fibres. The specialized compact
cohomology has the component-span codimension bound in the original
frequency space. Transferring it to an abstract rank requires a comparison
with the same Fourier family and character. -/

@[expose] public noncomputable section
open CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier

private theorem curveSupport_codim_of_offExceptions {k : Type} [Field k]
    {p n m : ℕ} (T : Twists k p n m) (z : Vec (Alg k) p) (dim : affineDim (T.domain z) = 1)
    (W : Set (Vec (Alg k) m)) (off : ∀ w, w ∉ T.levelExceptions 1 z → w ∉ W)
    (a : ℕ) (span : ∀ C, topComponent (T.domain z) C 1 → a ≤ finrank (Alg k) (outputDirections (T.D z) C)) :
    codimAtLeast W a := by
  have curve : affineDim (T.domain z) = ↑(1 : ℕ) := by simpa using dim
  apply fourier_topSupport_codim (T.domain z) curve
    (fun x ↦ eval (Fin.append z x) (geometric T.phase)) (T.D z) W _ span
  intro w hw
  apply (T.levelExceptions_iff z w curve zero_lt_one).mp
  by_contra out
  exact off w out hw

/-- For the actual regular-character tower, the support of every nontrivial
complex specialization in degree at least two obeys the component-span
bound uniformly over all geometric parameters and frequencies. -/
theorem fourier_curveAdicSupport_codim (b : ℕ) :
    ∃ p₀, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), (size : T.size b) → ∀ z,
        (dim : affineDim (T.domain z) = 1) → ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
        ∀ d a : ℕ, (∀ C, topComponent (T.domain z) C 1 → a ≤ finrank (Alg k) (outputDirections (T.D z) C)) →
          codimAtLeast {w | ¬IsZero (T.curveAdicCohomology size z w dim ι ψ (d+2))} a := by
  obtain ⟨p₀,van⟩ := fourier_uniformOriginalCurveAdic b
  refine ⟨p₀,?_⟩
  intro k _ _ good p n m T size z dim ι ψ nt d a span
  apply curveSupport_codim_of_offExceptions T z dim _ _ a span
  intro w out nonzero
  exact nonzero (van k good p n m T size z w dim out ι ψ nt d)

/-- The top-stalk comparison needed to interpret the abstract rank on the
original untwisted Fourier family. Only the implication from vanishing
of the specialized compact groups to rank zero is needed. -/
def FourierCurveTopStalkComparison (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
    ∀ (b p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ ≠ 1 → (size : T.size b) →
      T.unit = 1 → T.finiteFibres → ∀ z w, (dim : affineDim (T.domain z) = 1) →
        (∀ ι : Coeff →+* ℂ, IsZero (T.curveAdicCohomology size z w dim ι ψ 2)) →
        H.rank T.family ψ (Fin.append z w) 2 = 0

/-- Identifying the rank with the dimension of the actual compact group for
one coefficient realization at each point supplies the top-stalk comparison. -/
theorem FourierCurveTopStalkComparison.of_rank_eq_finrank (H : EtaleData)
    (rank : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ (b p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ ≠ 1 → (size : T.size b) →
        T.unit = 1 → T.finiteFibres → ∀ z w, (dim : affineDim (T.domain z) = 1) →
          ∃ ι : Coeff →+* ℂ, H.rank T.family ψ (Fin.append z w) 2 =
            finrank Coeff (T.curveAdicCohomology size z w dim ι ψ 2)) : FourierCurveTopStalkComparison H := by
  intro k _ _ odd b p n m T ψ nt size unit finite z w dim zero
  obtain ⟨ι,eq⟩ := rank k odd b p n m T ψ nt size unit finite z w dim
  have := ModuleCat.isZero_iff_subsingleton.mp (zero ι)
  exact eq.trans finrank_zero_of_subsingleton

/-- The top-degree clause of the unweighted `Claim.fourierSupport` `supportStatement` on every
one-dimensional fibre, with the original rank operation at `(z,w)`. -/
theorem fourier_curveTopStalkSupport (H : EtaleData) (compare : FourierCurveTopStalkComparison H)
    (b : ℕ) : ∃ p₀, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ ≠ 1 → T.size b →
        T.unit = 1 → T.finiteFibres → ∀ z, affineDim (T.domain z) = 1 →
        ∀ a : ℕ, (∀ C, topComponent (T.domain z) C 1 → a ≤ finrank (Alg k) (outputDirections (T.D z) C)) →
          codimAtLeast {w | H.rank T.family ψ (Fin.append z w) 2 ≠ 0} a := by
  obtain ⟨p₀,van⟩ := fourier_uniformOriginalCurveAdic b
  refine ⟨max 2 p₀,?_⟩
  intro k _ _ good p n m T ψ nt size unit finite z dim a span
  apply curveSupport_codim_of_offExceptions T z dim _ _ a span
  intro w out nonzero
  exact nonzero (compare k (by omega) b p n m T ψ nt size unit finite z w dim
    (fun ι ↦ van k ((le_max_right ..).trans_lt good) p n m T size z w dim out ι ψ nt 0))

end DimensionGrowth
