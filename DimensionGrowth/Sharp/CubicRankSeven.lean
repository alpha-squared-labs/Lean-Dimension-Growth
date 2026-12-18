/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.RankManySeven
public import DimensionGrowth.Sharp.RankTwoSeven
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.RectangularCone
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
import Mathlib.Tactic

/-! Cubic cones with a base of dimension at most five. -/
@[expose] public noncomputable section
namespace DimensionGrowth
open SharpHeavy

def Claim.cubicSevenInNine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sharp K 9 (fun F _ ↦ effective F = 7)

theorem Result.cubicSevenInNine : Claim.cubicSevenInNine := by
  intro K _ _
  exact nine quotientMonomials boxesAndGrid_proved latticeMinima resultantCount
    rectangularCone_of_commonWidths cubicFivefolds_proved K

def Claim.cubicFiveBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 7 ≤ n → sharpEffective K n 3 7

theorem Result.cubicFiveBase : Claim.cubicFiveBase := by
  intro K _ _ n hn
  by_cases seven : n = 7
  · subst n
    obtain ⟨C,hc,all⟩ := Result.cubicFivefold K
    exact ⟨C,hc,fun F geo _ ↦ all F geo⟩
  have topRank : sharp K n (fun F _ ↦ effective F = 7) := by
    by_cases eight : n = 8
    · subst n
      exact eightFamily K
    by_cases eq : n = 9
    · subst n
      exact Result.cubicSevenInNine K
    obtain ⟨a,rfl⟩ : ∃ a, n = a+1+9 := ⟨n-10,by omega⟩
    have low := longRank quotientMonomials boxesAndGrid_proved latticeMinima resultantCount K a
      (Result.cubicSevenInNine K)
    obtain ⟨C,hc,count⟩ := join (highFamily K (a+1+9) (by omega)) low
    refine ⟨C,hc,?_⟩
    intro F geo B hb rank
    have bo : 1 ≤ B := by linarith
    apply count F geo B hb
    by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
    · exact Or.inl high
    exact Or.inr ⟨rank,(le_of_not_ge high).trans (Real.rpow_le_rpow_of_exponent_le bo (by norm_num))⟩
  obtain ⟨v,hv,lower⟩ := Result.cubicRankSix K n hn
  obtain ⟨u,hu,top⟩ := topRank
  refine ⟨v+u,by positivity,?_⟩
  intro F geo rank B hb
  by_cases small : effective F ≤ 6
  · exact (lower F geo small B hb).weaken
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hu.le) (by positivity))
  have final := top F geo B hb (by omega)
  rw [show (n:ℝ)-2+0 = ((n-2:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num,
    Real.rpow_natCast] at final
  exact final.weaken (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hv.le) (by positivity))

end DimensionGrowth
