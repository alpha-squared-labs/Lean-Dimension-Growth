/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPositiveOutputReduction
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimensionInduction
public import DimensionGrowth.Sharp.StableVertex
public import DimensionGrowth.Sharp.CubicSevenfold
import Mathlib.Tactic

/-! Short vertices are removed one at a time. The coefficients and the radius are tested anew after each quotient. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpFamily
open SharpHeavy


theorem nine (K : Type) [Field K] [NumberField K] (P : Poly K 9 → Prop) :
    sharp K 9 (fun F _ ↦ P F) := by
  obtain ⟨c,hc,cost⟩ := Result.cubicSevenfold K
  exact toFamily (by decide) ⟨c,hc,fun F geo B hb _ ↦ cost F geo B hb⟩

theorem induction (K : Type) [Field K] [NumberField K] (P : ∀ n : ℕ, Poly K n → Prop)
    (st : stable P)
    (free : ∀ n ≥ 10, ∃ A ≥ (1:ℝ), sharp K n (fun F B ↦ P n F ∧ 8 ≤ effective F ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B))) :
    ∀ n ≥ 9, sharp K n (fun F _ ↦ P n F) := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact nine K (P 9)
  | succ n hn ih =>
    obtain ⟨A,hA,small⟩ := free (n+1) (by omega)
    have vertex := Result.sharpStableVertex K n (by omega) P st ih A (zero_lt_one.trans_le hA)
    have lowRank := Result.cubicFiveBase K (n+1) (by omega)
    have low : sharp K (n+1) (fun F _ ↦ effective F ≤ 7) := by
      obtain ⟨c,hc,count⟩ := lowRank
      exact toFamily (by omega) ⟨c,hc,fun F geo B hb rank ↦ count F geo rank B hb⟩
    obtain ⟨c,hc,count⟩ := join (join low (highFamily K (n+1) (by omega))) (join vertex small)
    refine ⟨c,hc,?_⟩
    intro F geo B hb member
    apply count F geo B hb
    by_cases low' : effective F ≤ 7
    · exact Or.inl (Or.inl low')
    rcases le_total (B^(19/25:ℝ)) (coeffHeight F) with large|bound
    · exact Or.inl (Or.inr large)
    by_cases avoid : shortFree F (A*B)
    · exact Or.inr (Or.inr ⟨member,by omega,bound,avoid⟩)
    exact Or.inr (Or.inl ⟨member,avoid⟩)

end DimensionGrowth.SharpFamily
