/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointProjective
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourCount

/-! The small nonzero fibres of a four-output line system are counted at
all original heights. Only a surface over a nonzero geometric output
can contribute to the remaining ten-coordinate interval of the count with a base line and isolated points. -/

public noncomputable section
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

/-- The residual count for systems admitting a nonzero fibre of dimension at least two. -/
@[expose] def fourLargeMiddle : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singularCodim F 3 ∧
    geomNormal F 4 4 (fun Q ↦ linePointSystem Q ∧ ∃ y,y≠0 ∧ 1<affineDim (Q.fiber y)) ∧
    ¬singleLineFiniteModel 4 F ∧ B^(2/3:ℝ)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B))

variable (good : Claim.goodReduction) (budgetArith : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (support : Claim.fourNormalRows)
    (diagonal : Claim.fourNormalSingle)

include good budgetArith difference gauss base ι orth fourier support diagonal

/-- The original projective relative-height count with epsilon for either
base type at four outputs and small nonzero affine fibres. -/
theorem fourSmallProjective (seven : Claim.cubicSevenfolds) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4
      (fun M ↦ linePointSystem M ∧ ∀ y≠0,affineDim (M.fiber y)≤1)) := by
  apply linePoint_subfamily_allHeights seven K 4 le_rfl (by decide) _ (fun _ h ↦ h.1) _ n
  intro s ten
  obtain ⟨R,one,small⟩ := fourSmallShortFree good budgetArith difference gauss base ι orth fourier support diagonal K s ten
  refine ⟨R,one,(((strongCoefficientCutoff_proved K s).union small.withEpsilon).union
    (singleLineFourFinite_count seven K s)).monoFamily ?_⟩
  rintro F B _ ⟨⟨cod,M,model,baseType,levels⟩,free⟩
  rcases baseType with exterior|⟨line,gen⟩
  · by_cases high : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl (Or.inl ⟨by omega,high⟩)
    exact Or.inl (Or.inr ⟨⟨cod,M,model,exterior,levels⟩,le_of_not_ge high,free⟩)
  exact Or.inr ⟨M,model,line,gen,levels⟩

/-- Once the small-fibre estimates hold at the original heights, the
ten-coordinate interval requires a system with a large nonzero fibre. -/
theorem iff_fourLargeMiddle (seven : Claim.cubicSevenfolds) (single : Claim.fiveOutputsOneLine)
    (six : Claim.geometricSingularPlane) : Claim.lineAndIsolatedPoints ↔ fourLargeMiddle := by
  rw [iff_fourMiddle good budgetArith difference gauss base ι orth fourier support diagonal seven single six]
  constructor
  · intro mid K _ _
    obtain ⟨R,one,bound⟩ := mid K
    refine ⟨R,one,bound.monoFamily ?_⟩
    rintro F B _ ⟨cod,⟨M,model,shape,_⟩,rest⟩
    exact ⟨cod,⟨M,model,shape⟩,rest⟩
  intro mid K _ _
  obtain ⟨R,one,bound⟩ := mid K
  have small := fourSmallProjective good budgetArith difference gauss base ι orth fourier support diagonal seven K 10
  refine ⟨R,one,(small.union bound).monoFamily ?_⟩
  rintro F B _ ⟨cod,⟨M,model,shape⟩,rest⟩
  by_cases large : ∃ y,y≠0 ∧ 1<affineDim (M.fiber y)
  · exact Or.inr ⟨cod,⟨M,model,shape,large⟩,rest⟩
  exact Or.inl ⟨cod,M,model,shape,fun y nz ↦ le_of_not_gt (fun h ↦ large ⟨y,nz,h⟩)⟩

end DimensionGrowth.LinePoint
