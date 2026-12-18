/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencil
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LargeCodimensionTwoSpan
public import DimensionGrowth.Sharp.ShortRange
public import DimensionGrowth.Sharp.CubicFiveRadical
public import DimensionGrowth.Sharp.CubicLinearCases
public import DimensionGrowth.Sharp.CubicNinePencil
public import DimensionGrowth.Sharp.CubicNineQuadric
public import DimensionGrowth.Sharp.CubicLargeThree
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from LargeCodimensionTwoSpan. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

open SharpHeavy SharpEight

def Claim.cubicNineLinear : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 9 ≤ n →
    sharp K n (fun F _ ↦ effective F=9 ∧ singularCodim F 3 ∧ spanCase F 4)

theorem Result.cubicNineLinear : Claim.cubicNineLinear := by
  intro K _ _
  let P := fun n (F : Poly K n) ↦ effective F=9 ∧ singularCodim F 3 ∧ spanCase F 4
  refine SharpFamily.induction K P ?_ ?_
  · rintro n m F G L sur geo eq ⟨rank,cod,q⟩
    exact ⟨(surjectiveQuotient_effective L sur eq).symm.trans rank,
      ((surjectiveQuotient_singularGeometry L sur geo eq).1 3).mp cod,
      (surjectiveQuotient_spanCase L sur eq 4).mp q⟩
  intro n hn

  obtain ⟨M,hM,bound⟩ := (cubicLinearCases K n hn).join (cubicFiveRadical K n hn)
  refine ⟨M,hM,?_⟩
  apply restrict bound
  rintro F B geo ⟨⟨rank,cod,span⟩,eff,low,free⟩
  refine ⟨?_,low,free⟩
  by_cases rad : fiveSingleLineRadicalModel (geometric F)
  · exact Or.inr ⟨cod,rad⟩
  refine Or.inl ⟨eff,rank.le,cod,span,?_,rad⟩
  rintro ⟨N,model,_,gen,_⟩
  have eight : effective F=8 := genericallyFiniteNormal_effective geo.1 N model gen
  omega

def Claim.cubicNineThree : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
    sharp K n (fun F _ ↦ effective F=9 ∧ singularCodim F 3)

theorem Result.cubicNineThree : Claim.cubicNineThree := by
  intro K _ _ n hn
  apply restrict (join (join (cubicAmbientSpan K n (by omega)) (cubicHyperplaneSpan K n (by omega)))
    (join (cubicNinePencil K n (by omega)) (join (cubicNineQuadric K n (by omega)) (cubicNineLinear K n (by omega)))))
  rintro F _ geo ⟨eff,cod⟩
  by_cases linear : spanCase F 4
  · exact Or.inr (Or.inr (Or.inr ⟨eff,cod,linear⟩))
  obtain ⟨⟨j,le,span⟩,quad,_⟩ := possibleSpans K n F hn (by omega) geo cod
  interval_cases j
  · exact Or.inl (Or.inl ⟨cod,span⟩)
  · exact Or.inl (Or.inr ⟨cod,span⟩)
  · exact Or.inr (Or.inl ⟨eff,cod,span⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eff,cod,quad span,linear⟩))
  · exact (linear span).elim

end DimensionGrowth
