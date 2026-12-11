/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticPhaseDeck
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneRationalDeckTwists
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFinitePhaseRealization

/-! Assembly of WEIL2 from the arithmetic deck action on the compact
cohomology used for the geometric ranks. The weight theorem on strata,
the projector and the evaluation of its fixed points are proved separately. -/
public noncomputable section
open scoped Classical
set_option quotPrecheck false
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "t" => extendVec j.toRingHom z

/-- Data comparing the deck action with the shared spectral data at a phase fibre.
Frobenius roots through degree `2*n` occur in compact cohomology of arithmetic
strata. Translated fixed-point counts give traces, and the signed spectrum
records ranks and weight multiplicities. -/
structure PhaseDeckRealization (H : EtaleData) where
  operators : PhaseDeckOperators k
  strata : ∀ i : ℕ, i ≤ 2*n → ∀ α : ℂ, (operators.frobenius i).charpoly.IsRoot α →
    CompactWeightSource E (ι.comp (algebraMap ℚ_[2] Coeff)) i α
  translatedTrace : ∀ g : PhaseDeck k, (Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) : ℂ) =
    ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (operators.action i g ∘ₗ operators.frobenius i)
  spectrum : ∀ i, H.eigenvalues A ψ j z i = operators.signedSpectrum ψ i
  rank : ∀ i, H.rank A ψ (t) i = Module.finrank ℂ (operators.signedSpace ψ i)
  weightMultiplicity : ∀ i w, H.weightRank A ψ (t) i w =
    ((operators.signedSpectrum ψ i).filter (fun α ↦ ‖α‖ = residueSize E^((w : ℝ)/2))).card

variable (seed : EtaleData)
local notation "H" => ((withFinitePhaseSpectra seed).withBettiGraphRanks ι).withGeometricRanks ι

theorem phaseTraceAt_of_deckRealization (odd : ringChar k ≠ 2) {b : ℕ} (size : A.bounded b)
    (model : PhaseDeckRealization j A desc z ι ψ (H)) : phaseTraceAt A ψ j z (H) := by
  have cap (i : ℕ) (hi : 2*n < i) : (H).rank A ψ (t) i = 0 :=
    geometricGraphRanks_above_dimension _ ι A size (t) odd ψ
      ((affineDim_mono (Set.subset_univ (A.domain (t)))).trans_eq (affineDim_univ n)) hi
  have count (i : ℕ) : ((H).eigenvalues A ψ j z i).card = (H).rank A ψ (t) i := by
    rw [model.spectrum,model.rank,model.operators.signedSpectrum_card]
  constructor
  · intro i
    refine ⟨count i,?_,fun w ↦ (model.spectrum i).symm ▸ model.weightMultiplicity i w,cap i⟩
    intro α hα
    by_cases le : i ≤ 2*n
    · rw [model.spectrum] at hα
      obtain ⟨w,hw,_,val⟩ := (model.strata i le α (model.operators.signedSpectrum_root ψ i α hα)).weight E _
      exact ⟨w,hw,val⟩
    · have zero := Multiset.card_eq_zero.mp ((count i).trans (cap i (by omega)))
      simp [zero] at hα
  · simp_rw [model.spectrum]
    exact model.operators.signedSpectrum_trace j A desc z ψ odd size model.translatedTrace

def InfinitePhaseDeckModels (D : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → ∀ desc : A.definedOver, (∃ b, A.bounded b) → ψ ≠ 1 →
    ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (j : E →ₐ[k] Alg k) (z : Vec E m), (A.domain (extendVec j.toRingHom z)).Infinite →
        Nonempty (PhaseDeckRealization j A desc z ι ψ D)

theorem traceAndWeights_of_infiniteDeckModels (models : InfinitePhaseDeckModels ι (H)) : Claim.traceAndWeights (H) := by
  apply (traceAndWeights_iff_infinitePhase seed ι).mpr
  intro k _ _ m n A ψ odd desc size nt E _ _ _ _ j z inf
  obtain ⟨b,bounded⟩ := size
  exact phaseTraceAt_of_deckRealization j A desc z ι ψ seed odd bounded
    (models k m n A ψ odd desc ⟨b,bounded⟩ nt E j z inf).some

end DimensionGrowth.Deligne
