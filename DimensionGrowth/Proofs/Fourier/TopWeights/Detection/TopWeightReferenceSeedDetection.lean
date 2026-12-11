/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSeedDetection
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCurveSignature
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization

/-! One arithmetic seed for the original fourth moment, the signed trace over
odd finite fields and their extensions, and the marked curve systems. -/
public noncomputable section
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

/-- The actual Artin–Schreier–Kummer graph rows give top-weight
detection on the public realization while retaining its WEIL2 and
marked-curve witnesses. -/
theorem referenceEtale_topWeightDetection : Inference.detectTopWeight referenceEtale := by
  apply referenceEtale_detectTopWeight_of_graph_exists
  let initial := Classical.choice etaleSignature_nonempty
  let raw := initial.withGeometricCurveSystems
  let e := geometricCoefficientEmbedding
  let spectral := Deligne.withCompactFibreSpectra raw e
  let arithmetic := Deligne.withClosedFibreSpectra spectral e
  let seed := Deligne.withFinitePhaseSpectra (Deligne.withAffineFibreSpectra arithmetic)
  refine ⟨seed,⟨?_,?_⟩,Deligne.arithmeticSeed_detectTopWeight raw e⟩
  · exact Deligne.traceAndWeights_of_nonprincipalSpectra raw e
      (Deligne.nonprincipalSpectra_of_polynomialFibres raw e (Deligne.polynomialFibreSpectra raw e))
  · intro k _ _ P L odd
    exact Fourier.geometricCurveSignature_curveFormula P initial L odd

end DimensionGrowth
