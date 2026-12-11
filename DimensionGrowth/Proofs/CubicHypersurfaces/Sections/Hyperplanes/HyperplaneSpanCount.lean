/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanInduction
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.RectangularCone
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights

/-! The count for the hyperplane-span branch in the original coordinates
over every fixed number field. The sixfold bound needed in the rectangular
estimate is the dimension-six instance of `Claim.lowDimensionalCubics`. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem hyperplaneSpan_shortFreeCount (hilbert : Claim.quadraticIdealOfSpan)
    (rect : Claim.eightWeightAlternatives) (frames : Claim.quotientMonomials)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
      spanCase F 1 ∧ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  classical
  obtain ⟨A,one,choose⟩ := frames K n 8
  refine ⟨A,one.le,(rect K n A hn one.le).monoFamily ?_⟩
  rintro F B geo ⟨rank,cod,hyper,height,free⟩
  obtain ⟨G,w,frame⟩ := choose F geo rank
  have ⟨L,sur,values,weights,_,_⟩ := frame
  have base := surjectiveQuotient_geoForm L sur geo values
  have eff := (surjectiveQuotient_effective L sur values).symm.trans rank
  have bound := hyperplaneSpan_weightBound hilbert base eff
    (((surjectiveQuotient_singularGeometry L sur geo values).1 3).mp cod)
    ((surjectiveQuotient_spanCase L sur values 1).mp hyper) weights
  have normal : ¬singularCodim F 1 := by
    rintro ⟨a,d₁,c₁⟩
    obtain ⟨b,d₃,c₃⟩ := cod
    have eq : a=b := by exact_mod_cast d₁.symm.trans d₃
    omega
  refine ⟨rank,normal,height,free,G,w,frame,?_⟩
  by_cases heavy : 1/2<Finset.univ.sup' Finset.univ_nonempty w
  · exact Or.inl ⟨heavy,by linarith⟩
  · exact Or.inr ⟨le_of_not_gt heavy,by linarith [le_of_not_gt heavy]⟩

/-- The count when a maximal singular component spans a hyperplane follows from low-dimensional
estimates, a coefficient-height cutoff and vertex induction. All lattice, divisor and box
implications used for the weighted count have independent proofs over the original field. -/
theorem hyperplaneSpan_of_weights (hilbert : Claim.quadraticIdealOfSpan)
    (small : Claim.basesThroughFive) (low : Claim.lowDimensionalCubics)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction)
    (boxes : Claim.boxesAndGrid) : Claim.hyperplaneSpan := by
  have six : Claim.cubicSixfolds := fun K _ _ N ε pos ↦
    (low K N ε pos).monoFamily (fun _ eq ↦ eq ▸ ⟨by decide,by decide⟩)
  have rect := eightWeightAlternatives_of_tenBinary boxes latticeMinima resultantCount
    rectangularCone_of_commonWidths six (eightWeight_tenBinaryCount boxes latticeMinima resultantCount)
  exact hyperplaneSpan_of_shortFreeCounts hilbert small low strong ind boxes
    (fun K _ _ n hn _ ↦ hyperplaneSpan_shortFreeCount hilbert rect quotientMonomials K n hn)

end DimensionGrowth
