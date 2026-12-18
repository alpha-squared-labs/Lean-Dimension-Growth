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

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanCount
public import DimensionGrowth.Sharp.CubicEightWeights
public import DimensionGrowth.Sharp.StableInduction
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from HyperplaneSpanCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth


def Claim.cubicHyperplaneSpan : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 9 ≤ n →
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ spanCase F 1)

theorem Result.cubicHyperplaneSpan : Claim.cubicHyperplaneSpan := by
  intro K _ _
  let P := fun n (F : Poly K n) ↦ singularCodim F 3 ∧ spanCase F 1
  refine SharpFamily.induction K P ?_ ?_
  · rintro n m F G L onto geo eq ⟨cod,hyper⟩
    exact ⟨((surjectiveQuotient_singularGeometry L onto geo eq).1 3).mp cod,
      (surjectiveQuotient_spanCase L onto eq 1).mp hyper⟩
  intro n hn
  classical
  obtain ⟨A,one,choose⟩ := quotientMonomials K n 8
  refine ⟨A,one.le,SharpEight.restrict (cubicEightWeights K n A hn one.le) ?_⟩
  rintro F B geo ⟨⟨cod,hyper⟩,high,height,free⟩
  have rank := le_antisymm (hyperplaneSpan_effective_le_eight quadraticIdealOfSpan geo cod hyper) high
  obtain ⟨G,w,frame⟩ := choose F geo rank
  have ⟨L,sur,values,weights,_,_⟩ := frame
  have base := surjectiveQuotient_geoForm L sur geo values
  have eff := (surjectiveQuotient_effective L sur values).symm.trans rank
  have bound := hyperplaneSpan_weightBound quadraticIdealOfSpan base eff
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

end DimensionGrowth
