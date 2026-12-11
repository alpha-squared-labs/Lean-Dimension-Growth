/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightRegularFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightSquareCount

/-! The binary block in ten original coordinates. The discriminant test
is made on the coefficient polynomials, before specializing the six base
coordinates. Thus both counts apply uniformly to the same family. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The two remaining long vertex directions are allowed over every fixed
number field. For a regular binary block the critical numerator is nonzero
by normality in codimension one. A block of generic rank one gives the
linear counting direction on the original lattice. -/
theorem eightWeight_tenBinaryCount (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 ≤ A) :
    withEpsilon K 10 (eightWeightTenBinary A) := by
  apply ((eightWeight_regularBinaryCount boxes lattice K hA).union
    (eightWeight_squareBinaryCount boxes lattice lin K hA)).monoFamily
  rintro F B geo ⟨rank,normal,low,free,G,w,frame,block⟩
  have ⟨L,sur,values,_⟩ := frame
  let σ := Tuple.sort w
  have geoG := surjectiveQuotient_geoForm L sur geo values
  have rankG := (surjectiveQuotient_effective L sur values).symm.trans rank
  have binary := block.2.2.2.2.2.2.2.1
  have degree := block.2.2.2.2.2.1
  obtain ⟨q,dq,hom,model⟩ := cubicBinaryBlock_coefficients (m := 6) G σ geoG.1.totalDegree_le binary
  have pivot := binaryBlock_square_ne_zero model degree
  by_cases hd : affineBinaryDiscriminant q = 0
  · exact Or.inr ⟨rank,low,free,G,w,frame,block,q,hom geoG.1,model,pivot,hd⟩
  · have hm := binaryBlockCritical_ne_zero geo normal G L sur values σ q model pivot hd
    exact Or.inl ⟨low,free,G,w,frame,block,regularBinaryChart_of_model G σ rankG q dq model pivot hd hm⟩

end DimensionGrowth
