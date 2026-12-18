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
public import DimensionGrowth.Sharp.CubicEightTen
public import DimensionGrowth.Sharp.CubicNineThree
public import DimensionGrowth.Sharp.StableInduction
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from LargeCodimensionTwoSpan. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open SharpHeavy SharpEight


def Claim.cubicEightThree : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 9 ≤ n →
    sharp K n (fun F _ ↦ effective F=8 ∧ singularCodim F 3)

theorem Result.cubicEightThree : Claim.cubicEightThree := by
  intro K _ _
  let P := fun n (F : Poly K n) ↦ effective F=8 ∧ singularCodim F 3
  refine SharpFamily.induction K P ?_ ?_
  · rintro n m F G L sur geo eq ⟨rank,cod⟩
    exact ⟨(surjectiveQuotient_effective L sur eq).symm.trans rank,
      ((surjectiveQuotient_singularGeometry L sur geo eq).1 3).mp cod⟩
  intro n hn
  have boxes : ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
    rcases hn.eq_or_lt with eq|larger
    · subst n
      exact cubicEightTen K
    exact (cubicLongKernel K n).1 larger
  obtain ⟨M,hM,bound⟩ := boxes
  exact ⟨M,hM,restrict bound fun _ _ _ h ↦ ⟨h.1.1,h.1.2,h.2.2⟩⟩

def Claim.cubicAllThree : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
    sharp K n (fun F _ ↦ singularCodim F 3)

theorem Result.cubicAllThree : Claim.cubicAllThree := by
  intro K _ _ n hn
  have low : sharp K n (fun F _ ↦ effective F ≤ 7) := by
    obtain ⟨c,hc,count⟩ := cubicFiveBase K n (by omega)
    exact toFamily (by omega) ⟨c,hc,fun F geo B hb rank ↦ count F geo rank B hb⟩
  apply restrict (join (join low (cubicEightThree K n (by omega)))
    (join (cubicNineThree K n hn) (cubicLargeThree K n hn)))
  intro F _ _ cod
  by_cases small : effective F ≤ 7
  · exact Or.inl (Or.inl small)
  by_cases eight : effective F = 8
  · exact Or.inl (Or.inr ⟨eight,cod⟩)
  by_cases nine : effective F = 9
  · exact Or.inr (Or.inl ⟨nine,cod⟩)
  exact Or.inr (Or.inr ⟨by omega,cod⟩)

end DimensionGrowth
