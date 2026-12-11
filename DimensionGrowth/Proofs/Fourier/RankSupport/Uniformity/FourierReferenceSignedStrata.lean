/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedOrderLissity
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceCurveFormula
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinarySupport
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
import all DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization

/-! On the chosen public realization a bounded signed equation chart with
lisse first precision can be removed from the residual stratification
problem without supplying its own lissity predicate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier FiniteParameterChart
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {p n : ℕ} (A : Phase k p n) (I : Ideal (Poly (Alg k) p))
    (D : Poly (Alg k) p) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

/-- The chart at its own original coefficient order supplies the actual
finite-type locally constant compact cohomology sheaf at every precision. -/
theorem SignedOrderPhaseChart.signedCompactLissity (odd : ringChar k ≠ 2) (i : ℕ)
    (chart : SignedOrderPhaseChart A I D ι ψ) : SignedCompactLissity ι ψ A i (points I D) := by
  cases chart with
  | ofEquations R J F H B hR hZ j t unit et labels first =>
    let g := Spec.map (CommRingCat.ofHom t)
    refine .ofEquations odd _ (inclusion I D) (FiniteParameterChart.immersion I D)
      (fun z ↦ Spec.map (CommRingCat.ofHom (FiniteParameterChart.evaluation I D z)))
      (FiniteParameterChart.coordinates I D) (FiniteParameterChart.image I D) R J F H unit et j g ?_ ?_
    · intro z
      obtain ⟨l⟩ := labels z
      refine ⟨l.specialization,?_,l.domain,fun x hx ↦ ⟨l.phase x hx,l.weight x hx⟩⟩
      dsimp only [g]
      rw [← Spec.map_comp]
      exact congrArg (fun a : R →+* Alg k ↦ Spec.map (CommRingCat.ofHom a)) l.coordinates
    · let loc := signedOrder_allPrecisions_afterInverseImage ι ψ _ et (Ideal.Quotient.mk J F) B (B.obj _ hR) _ j unit odd g first
      exact fun t ↦ loc t i

local notation "ι₀" => geometricCoefficientEmbedding
local notation "G" seed:arg => (EtaleData.withGeometricRanks (EtaleData.withBettiGraphRanks seed geometricCoefficientEmbedding) geometricCoefficientEmbedding)

/-- The trace/weight and marked-curve constraints alone admit opposite
lissity at any specified input, even with exactly the public graph ranks. -/
theorem traceCurveSeeds_disagreeOnLissity (i : ℕ) (U : Set (Vec (Alg k) p)) :
    ∃ yes no : EtaleData, (Claim.traceAndWeights (G yes) ∧ MarkedCurveFormulas (G yes)) ∧
      (Claim.traceAndWeights (G no) ∧ MarkedCurveFormulas (G no)) ∧
      (∀ z d, (G yes).rank A ψ z d = referenceEtale.rank A ψ z d ∧
        (G no).rank A ψ z d = referenceEtale.rank A ψ z d) ∧
      (G yes).lisse A ψ i U ∧ ¬ (G no).lisse A ψ i U := by
  let yes : EtaleData := { referenceEtaleGraphSeed with lisse := fun _ _ d _ ↦ d = i }
  let no : EtaleData := { referenceEtaleGraphSeed with lisse := fun _ _ d _ ↦ d ≠ i }
  exact ⟨yes,no,⟨Deligne.referenceEtale_traceAndWeights,referenceEtale_markedCurveFormulas⟩,
    ⟨Deligne.referenceEtale_traceAndWeights,referenceEtale_markedCurveFormulas⟩,
    fun _ _ ↦ ⟨rfl,rfl⟩,rfl,fun h ↦ h rfl⟩

/-- The complexity of the component and the cut precedes any choice of
models. This exclusion tests actual signed geometry alone. -/
def coveredReferenceSignedEquations (C : Set (Vec (Alg k) p)) (t : ℕ) : Prop :=
  let I := vanishingIdeal (Alg k) C
  complexity C t ∧ ∃ D : Poly (Alg k) p, D ∉ I ∧ D.totalDegree ≤ t ∧ SignedOrderPhaseChart A I D ι₀ ψ

/-- Outside the previously established finite cases it remains to provide
uniform models only on components with no bounded signed equation chart.
The single bound is quantified before the characteristic and character. -/
def RemainingReferenceSignedStrata (budget : ℕ → ℕ → ℕ := fun b c ↦ b+c+1) : Prop :=
  ∀ b c (p n : Fin (b+1)) (s : IntegralPhaseFormats b),
    ∃ u, ∀ (k : Type) [Field k] [Fintype k]
      (θ : MvPolynomial (PhaseParameterVariables p.val n.val b s) ℤ →+* Alg k)
      (A : Phase k p.val n.val) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (size : A.bounded b),
      IntegralPatternPresentsPhase A s θ → ψ ≠ 1 → ∀ i e (S C : Set (Vec (Alg k) p.val)),
      complexity S c → affineDim S = ↑(e : ℕ) → ∀ top : topComponent S C e,
      ¬ coveredFinitePositive referenceEtaleSeed ι₀ A size odd top ψ i c →
      ¬ coveredFiniteTable referenceEtaleSeed ι₀ A C ψ i (budget b c) →
      ¬ coveredEtalePresentation referenceEtaleSeed ι₀ A C ψ i (budget b c) →
      ¬ coveredReferenceSignedEquations A ψ C (budget b c) →
      ∃ U, complexity U u ∧ Nonempty (LisseStalkModel referenceEtale A ψ i U) ∧ dimAtMost (C \ U) ((e:ℤ)-1)

/-- Uniform lisse rank strata for the reference étale realization, using the cohomology
of the signed principal charts. -/
theorem referenceEtale_uniformStrata_of_remainingSignedStrata (budget : ℕ → ℕ → ℕ)
    (rest : RemainingReferenceSignedStrata budget) :
    ∀ b : ℕ, ∃ B, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ i,
    ∃ L : List (Set (Vec (Alg k) p)), L.length ≤ B ∧ (∀ x, ∃ U ∈ L, x ∈ U) ∧
      ∀ U ∈ L, complexity U B ∧ referenceEtale.lisse A ψ i U ∧
        ∀ x ∈ U, ∀ y ∈ U, referenceEtale.rank A ψ x i = referenceEtale.rank A ψ y i := by
  classical
  by_cases full : ∃ seed : EtaleData, EtaleObligations (G seed)
  · exact (referenceEtale_obligations_of_graph_exists full).perverseFourierInput.1
  apply uniformStrata_of_generic referenceEtale
  apply genericLissePieces_of_models
  apply (genericLisseModels_iff_remainingSignedOrders referenceEtaleSeed ι₀ budget).mpr
  intro b c p n s
  obtain ⟨u,h⟩ := rest b c p n s
  refine ⟨u,fun k _ _ θ A ψ odd size pres nt i e S C cx dim top nf ntable ne ns ↦
    h k θ A ψ odd size pres nt i e S C cx dim top nf ntable ne ?_⟩
  rintro ⟨cc,D,nz,deg,chart⟩
  apply ns
  exact ⟨cc,D,nz,deg,chart,(referenceEtale_fallback_lisse full A ψ i _).mpr
    (Or.inl (chart.signedCompactLissity A _ D ι₀ ψ odd i))⟩

/-- The remaining stratum models are sufficient for the entire Fourier
node on the public realization used in `Claim.fourierSupport` and `Claim.scalarDilation`. -/
theorem referenceEtale_fourier_of_remainingSignedStrata (budget : ℕ → ℕ → ℕ)
    (rest : RemainingReferenceSignedStrata budget) : Claim.perverseFourierInput referenceEtale := by
  refine ⟨referenceEtale_uniformStrata_of_remainingSignedStrata budget rest,?_,?_,
    referenceEtale_markedCurveFormulas⟩
  · intro k _ _ p n m T ψ odd ⟨b,size⟩ fib nt z e i dim
    exact T.weightedDomain_rankCodimension size z referenceEtaleSeed geometricCoefficientEmbedding ψ odd nt fib e i dim
  · intro k _ _ m ψ L odd nt
    obtain ⟨hp,hs⟩ := referenceEtale_geometricFourier_iff k m ψ L odd nt
    exact ⟨hp.mpr,hs.mpr⟩

end DimensionGrowth.Fourier
