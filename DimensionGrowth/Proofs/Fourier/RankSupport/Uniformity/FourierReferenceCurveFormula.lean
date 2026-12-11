/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCurveSignature
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization

/-! The marked-curve Euler formula for the public étale realization. -/
public noncomputable section
namespace DimensionGrowth.Fourier

/-- Spectra of the arithmetic Frobenius on the phase fibres and the geometric
representations on the marked curves supply the two inputs on one graph seed. -/
theorem referenceEtale_markedCurveFormulas : MarkedCurveFormulas referenceEtale := by
  apply referenceEtale_markedCurveFormulas_of_graph_exists
  let raw := etaleSignature_nonempty.some.withGeometricCurveSystems
  let spectral := Deligne.withCompactFibreSpectra raw geometricCoefficientEmbedding
  let arithmetic := Deligne.withClosedFibreSpectra spectral geometricCoefficientEmbedding
  let seed := Deligne.withFinitePhaseSpectra (Deligne.withAffineFibreSpectra arithmetic)
  refine ⟨seed,Deligne.traceAndWeights_of_nonprincipalSpectra raw geometricCoefficientEmbedding
    (Deligne.nonprincipalSpectra_of_polynomialFibres raw geometricCoefficientEmbedding
      (Deligne.polynomialFibreSpectra raw geometricCoefficientEmbedding)),?_⟩
  intro k _ _ P L odd
  exact geometricCurveSignature_curveFormula P etaleSignature_nonempty.some L odd

end DimensionGrowth.Fourier
