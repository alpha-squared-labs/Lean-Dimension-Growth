/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleLissitySeed
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankInputs
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricGraphSignature

/-! A fixed complex embedding for all geometric fibres. The unspecified
operations can be chosen independently of any proof of the simultaneous
trace, weight, Fourier and specialization obligations. -/

@[expose] public noncomputable section
namespace DimensionGrowth
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def geometricCoefficientEmbedding : Coeff →+* ℂ :=
  (Deligne.extendCountableComplexEmbedding (K := ℚ) (Deligne.adicCoefficientCard_le 2 Coeff)
    (algebraMap ℚ ℂ)).choose

/-- The signature itself is inhabited, before imposing any cohomological
identities. This is used only to define Hilbert choice on the signature. -/
theorem etaleSignature_nonempty : Nonempty EtaleData :=
  ⟨{ rank := fun _ _ _ _ ↦ 0
     weightRank := fun _ _ _ _ _ ↦ 0
     lisse := fun _ _ _ _ ↦ True
     eigenvalues := fun _ _ _ _ _ ↦ 0
     specialization := fun _ _ _ _ _ ↦ ⟨0,0,0⟩
     complex := fun _ _ _ _ ↦ Unit
     perverse := fun _ ↦ True
     simplePerverse := fun _ ↦ True
     fourier := fun _ x ↦ x
     curveSystem := fun _ _ _ _ ↦ Unit
     curveRank := fun _ ↦ 0
     curveCompactRank := fun _ _ ↦ 0
     swan := fun _ _ ↦ 0 }⟩

local notation "graphRealization" seed:arg =>
  (EtaleData.withGeometricRanks (EtaleData.withBettiGraphRanks seed geometricCoefficientEmbedding)
    geometricCoefficientEmbedding)

/-- The marked-curve Euler formula in the fourth clause of FOURIER. -/
def Fourier.MarkedCurveFormulas (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → Fourier.CurveFormula E L

local notation "traceAndCurves" seed:arg =>
  Claim.traceAndWeights (graphRealization seed) ∧ Fourier.MarkedCurveFormulas (graphRealization seed)

/-- Recording witnessed lissity preserves the compact graph ranks in all
degrees, including the original fallback for unbounded phases. -/
theorem graphSeed_signedLissity_rank (seed : EtaleData) {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (A : Phase k p n) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) :
    (graphRealization (Fourier.withSignedCompactLissity seed geometricCoefficientEmbedding)).rank A ψ z i =
      (graphRealization seed).rank A ψ z i := by
  rfl

theorem graphSeed_signedLissity_trace (seed : EtaleData) :
    Claim.traceAndWeights (graphRealization (Fourier.withSignedCompactLissity seed geometricCoefficientEmbedding)) ↔
      Claim.traceAndWeights (graphRealization seed) := by
  simp only [Claim.traceAndWeights,graphSeed_signedLissity_rank]
  rfl

theorem graphSeed_signedLissity_curves (seed : EtaleData) :
    Fourier.MarkedCurveFormulas (graphRealization (Fourier.withSignedCompactLissity seed geometricCoefficientEmbedding)) ↔
      Fourier.MarkedCurveFormulas (graphRealization seed) := by
  unfold Fourier.MarkedCurveFormulas Fourier.CurveFormula
  rfl

/-- Principal-open certificates preserve all original compact graph ranks. -/
theorem graphSeed_principalLissity_rank (seed : EtaleData) {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (A : Phase k p n) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) :
    (graphRealization (Fourier.withPrincipalOpenLissity seed geometricCoefficientEmbedding)).rank A ψ z i =
      (graphRealization seed).rank A ψ z i := rfl

theorem graphSeed_principalLissity_trace (seed : EtaleData) :
    Claim.traceAndWeights (graphRealization (Fourier.withPrincipalOpenLissity seed geometricCoefficientEmbedding)) ↔
      Claim.traceAndWeights (graphRealization seed) := by
  simp only [Claim.traceAndWeights,graphSeed_principalLissity_rank]
  rfl

theorem graphSeed_principalLissity_curves (seed : EtaleData) :
    Fourier.MarkedCurveFormulas (graphRealization (Fourier.withPrincipalOpenLissity seed geometricCoefficientEmbedding)) ↔
      Fourier.MarkedCurveFormulas (graphRealization seed) := by
  unfold Fourier.MarkedCurveFormulas Fourier.CurveFormula
  rfl

local notation "traceCurvesTop" seed:arg =>
  traceAndCurves seed ∧ Claim.detectTopWeight (graphRealization seed)

/-- On the fallback branch, the trace, marked curves and fourth-moment
detection use one seed whenever these three have a common witness. -/
def referenceEtaleTraceCurveSeed : EtaleData := by
  classical
  exact if all : ∃ seed : EtaleData, traceCurvesTop seed then all.choose
    else if both : ∃ seed : EtaleData, traceAndCurves seed then both.choose
    else @Classical.epsilon _ etaleSignature_nonempty fun seed ↦ Claim.traceAndWeights (graphRealization seed)

private theorem traceCurveSeed_trace (h : ∃ seed : EtaleData, Claim.traceAndWeights (graphRealization seed)) :
    Claim.traceAndWeights (graphRealization referenceEtaleTraceCurveSeed) := by
  classical
  by_cases all : ∃ seed : EtaleData, traceCurvesTop seed
  · simpa only [referenceEtaleTraceCurveSeed,dite_eq_left all] using all.choose_spec.1.1
  by_cases both : ∃ seed : EtaleData, traceAndCurves seed
  · simpa only [referenceEtaleTraceCurveSeed,dite_eq_right all,dite_eq_left both] using both.choose_spec.1
  · simpa only [referenceEtaleTraceCurveSeed,dite_eq_right all,dite_eq_right both] using Classical.epsilon_spec h

private theorem traceCurveSeed_curves (both : ∃ seed : EtaleData, traceAndCurves seed) :
    Fourier.MarkedCurveFormulas (graphRealization referenceEtaleTraceCurveSeed) := by
  classical
  by_cases all : ∃ seed : EtaleData, traceCurvesTop seed
  · simpa only [referenceEtaleTraceCurveSeed,dite_eq_left all] using all.choose_spec.1.2
  · simpa only [referenceEtaleTraceCurveSeed,dite_eq_right all,dite_eq_left both] using both.choose_spec.2

theorem graphSeed_constructibleLissity_curves (seed : EtaleData) :
    Fourier.MarkedCurveFormulas (graphRealization (Fourier.withConstructibleSignedLissity seed geometricCoefficientEmbedding)) ↔
      Fourier.MarkedCurveFormulas (graphRealization seed) := Iff.rfl

/-- The geometric rank realization carries the simultaneous étale obligations when supplied and
records lissity when witnessed by the signed compact cohomology. -/
def referenceEtaleRankCurveSeed : EtaleData := by
  classical
  exact if h : ∃ seed : EtaleData, EtaleObligations (graphRealization seed) then h.choose
    else Fourier.withSignedCompactLissity
      (Fourier.withPrincipalOpenLissity
        (Fourier.withConstructibleSignedLissity referenceEtaleTraceCurveSeed geometricCoefficientEmbedding)
        geometricCoefficientEmbedding) geometricCoefficientEmbedding

/-- Install the geometric complex fields on both branches of the rank and curve choice. -/
def referenceEtaleGraphSeed : EtaleData :=
  referenceEtaleRankCurveSeed.withGeometricFourier geometricCoefficientEmbedding

/-- The common seed carries compact cohomology ranks on bounded regular graphs. -/
def referenceEtaleSeed : EtaleData :=
  referenceEtaleGraphSeed.withBettiGraphRanks geometricCoefficientEmbedding

def referenceEtale : EtaleData :=
  referenceEtaleSeed.withGeometricRanks geometricCoefficientEmbedding

theorem referenceEtale_obligations_of_graph_exists
    (h : ∃ seed : EtaleData, EtaleObligations
      ((seed.withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks
        geometricCoefficientEmbedding)) :
    EtaleObligations referenceEtale := by
  apply Fourier.geometricGraphFourier_obligations
  simpa only [referenceEtaleRankCurveSeed,dite_eq_left h] using h.choose_spec

/-- A WEIL2 witness for the prescribed compact graph and geometric ranks
suffices for the public trace and weight conclusion on its own. -/
theorem referenceEtale_traceAndWeights_of_graph_exists
    (h : ∃ seed : EtaleData, Claim.traceAndWeights (graphRealization seed)) :
    Claim.traceAndWeights referenceEtale := by
  classical
  by_cases full : ∃ seed : EtaleData, EtaleObligations (graphRealization seed)
  · exact (referenceEtale_obligations_of_graph_exists full).traceAndWeights
  change Claim.traceAndWeights (graphRealization referenceEtaleRankCurveSeed)
  simpa only [referenceEtaleRankCurveSeed,dite_eq_right full,graphSeed_signedLissity_trace,
    graphSeed_principalLissity_trace,Fourier.constructibleSignedLissity_trace] using traceCurveSeed_trace h

/-- A common graph seed for WEIL2 and the marked-curve Euler formula gives
the fourth Fourier clause on the chosen public realization. -/
theorem referenceEtale_markedCurveFormulas_of_graph_exists
    (both : ∃ seed : EtaleData, traceAndCurves seed) : Fourier.MarkedCurveFormulas referenceEtale := by
  classical
  by_cases full : ∃ seed : EtaleData, EtaleObligations (graphRealization seed)
  · exact (referenceEtale_obligations_of_graph_exists full).perverseFourierInput.2.2.2
  · change Fourier.MarkedCurveFormulas (graphRealization referenceEtaleRankCurveSeed)
    simpa only [referenceEtaleRankCurveSeed,dite_eq_right full,graphSeed_signedLissity_curves,
      graphSeed_principalLissity_curves,graphSeed_constructibleLissity_curves] using traceCurveSeed_curves both

/-- The graph ranks and weight ranks used in the fourth moment are
unchanged by all three fallback lissity certificates. -/
theorem referenceEtale_detectTopWeight_of_graph_exists (joint : ∃ seed : EtaleData, traceCurvesTop seed) :
    Inference.detectTopWeight referenceEtale := by
  classical
  intro support trace
  by_cases full : ∃ seed : EtaleData, EtaleObligations (graphRealization seed)
  · exact (referenceEtale_obligations_of_graph_exists full).detectTopWeight support trace
  have top : Claim.detectTopWeight (graphRealization referenceEtaleTraceCurveSeed) := by
    simpa only [referenceEtaleTraceCurveSeed,dite_eq_left joint] using joint.choose_spec.2
  change Claim.detectTopWeight (graphRealization referenceEtaleRankCurveSeed)
  rw [referenceEtaleRankCurveSeed,dite_eq_right full]
  exact top

/-- On the fallback branch the reference lissity records the signed compact
images on closed, principal-open and general constructible fibres, together
with the original trace/curve choice. -/
theorem referenceEtale_fallback_lisse
    (noFull : ¬ ∃ seed : EtaleData, EtaleObligations (graphRealization seed))
    {k : Type} [Field k] [Fintype k] {p n : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (i : ℕ) (U : Set (Vec (Alg k) p)) :
    referenceEtale.lisse A ψ i U ↔ Fourier.SignedCompactLissity geometricCoefficientEmbedding ψ A i U ∨
      Fourier.PrincipalOpenSignedLissity geometricCoefficientEmbedding ψ A i U ∨
      Fourier.ConstructibleSignedCompactLissity geometricCoefficientEmbedding ψ A i U ∨
      referenceEtaleTraceCurveSeed.lisse A ψ i U := by
  simp only [referenceEtale, referenceEtaleSeed, referenceEtaleGraphSeed, referenceEtaleRankCurveSeed, dite_eq_right noFull]
  rfl

/-- Over every odd finite field the complex operations of the public reference
are the geometric ones, including their carrier and both predicates. -/
theorem referenceEtale_geometricComplexOperations (k : Type) [Field k] [Fintype k] (m : ℕ)
    (odd : ringChar k ≠ 2) :
    letI := Fourier.geometricCoefficientTwo k odd
    (⟨referenceEtale.complex k m,referenceEtale.perverse,referenceEtale.simplePerverse,
      referenceEtale.fourier⟩ : Fourier.ComplexOperations k) =
      Fourier.geometricComplexOperations k m geometricCoefficientEmbedding := by
  change Fourier.complexOperationsOnField k m geometricCoefficientEmbedding referenceEtaleRankCurveSeed = _
  unfold Fourier.complexOperationsOnField
  rw [dite_eq_left odd]

/-- The third clause of FOURIER on the realization also used for graph ranks,
Frobenius traces, and the marked-curve Euler formula. -/
theorem referenceEtale_geometricFourier_iff (k : Type) [Field k] [Fintype k] (m : ℕ)
    (ψ : AddChar k ℂ) (L : referenceEtale.complex k m) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    (referenceEtale.perverse (referenceEtale.fourier ψ L) ↔ referenceEtale.perverse L) ∧
    (referenceEtale.simplePerverse (referenceEtale.fourier ψ L) ↔ referenceEtale.simplePerverse L) :=
  Fourier.geometricGraphFourier_iff referenceEtaleRankCurveSeed geometricCoefficientEmbedding k m ψ L odd nt

theorem referenceEtale_geometricFibreRanks : GeometricFibreRanks referenceEtale :=
  geometricRanks_fibre _ _

theorem referenceEtale_curveStalkComparison : FourierCurveTopStalkComparison referenceEtale :=
  FourierCurveTopStalkComparison.of_rank_eq_finrank _ (fun _ _ _ _ _ _ _ _ T ψ _ size unit _ z w dim ↦
    ⟨_,T.geometricRanks_curve size z w _ _ ψ dim unit 2⟩)

theorem referenceEtale_topDegreeTwists : Inference.topDegreeTwists referenceEtale :=
  fun trace betti _ ↦ PlanePhaseCover.topDegreeTwists_of_parameterRanks _ trace betti (geometricRanks_parameterRanks _ _)

end DimensionGrowth
