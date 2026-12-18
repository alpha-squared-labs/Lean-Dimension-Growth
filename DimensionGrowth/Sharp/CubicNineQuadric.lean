/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeRemaining
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateRankFiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineSharedRootLowSelectedRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineOneBinarySmallVertex
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineOneBinaryResidualVertex
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryIndependentMixing
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryDependentMixing
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryTernaryOrdinaryNode
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineOneBinaryRemaining
public import DimensionGrowth.Sharp.NineFlagBox
public import DimensionGrowth.Sharp.StableInduction
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from NineOneBinaryRemaining. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

def Claim.sharpNineRows : Prop := SharpFlag.WideTable

theorem Result.sharpNineRows : Claim.sharpNineRows :=
  SharpFlag.certificates (ninePositiveRows_proved Result.cubicRatio Result.traceAndWeights
    Result.uniformBetti Result.quadraticAndScalarSums Result.twoOutputMoment Result.squareOutputMoment
    Result.projectScalarStrata)

def Claim.cubicNineQuadric : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 9 ≤ n →
    sharp K n (fun F _ ↦ effective F = 9 ∧ singularCodim F 3 ∧ quadricSpan F ∧ ¬spanCase F 4)

theorem Result.cubicNineQuadric : Claim.cubicNineQuadric := by
  intro K _ _
  let P := fun n (F : Poly K n) ↦ effective F = 9 ∧ singularCodim F 3 ∧ quadricSpan F ∧ ¬spanCase F 4
  refine SharpFamily.induction K P ?_ ?_
  · rintro n m F G L sur geo eq ⟨rank,cod,q,no⟩
    obtain ⟨a,b⟩ := surjectiveQuotient_singularGeometry L sur geo eq
    exact ⟨(surjectiveQuotient_effective L sur eq).symm.trans rank,(a 3).mp cod,b.mp q,
      mt (surjectiveQuotient_spanCase L sur eq 4).mpr no⟩
  exact SharpFlag.nineFree sharpNineRows oppositeShifts.2 displacementBudget.2
    descendedQuadricFlag hessianFlagHeight K

end DimensionGrowth
