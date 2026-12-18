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
public import DimensionGrowth.Sharp.StableInduction
public import DimensionGrowth.Sharp.PolarFiveSharp
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Two unrestricted branches of the high-dimensional cubic bound. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpFamily SharpHeavy


theorem Result.sharpPolarFive : Claim.sharpPolarFive :=
  SharpFamily.freeLarge Result.goodReduction Result.quadraticAndScalarSums Result.polarSlice
    Result.smoothLeadingFormSum Result.displacementBudget.2

def Claim.cubicPolarFive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 9 ≤ n →
    sharp K n (fun F _ ↦ ∃ c ≥ 5, singularCodim F c)

theorem Result.cubicPolarFive : Claim.cubicPolarFive := by
  intro K _ _
  let family := fun n (F : Poly K n) ↦ ∃ c ≥ 5, singularCodim F c
  refine SharpFamily.induction K family ?_ ?_
  · rintro n m F G L onto geo eq ⟨c,hc,cod⟩
    exact ⟨c,hc,((surjectiveQuotient_singularGeometry L onto geo eq).1 c).mp cod⟩
  · intro n hn
    obtain ⟨A,ha,C,hc,count⟩ := sharpPolarFive K n hn
    exact ⟨A,ha,C,hc,fun F geo B hb h ↦ count F geo B hb ⟨h.1,h.2.2⟩⟩

def Claim.cubicAmbientSpan : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 9 ≤ n →
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ spanCase F 0)

theorem Result.cubicAmbientSpan : Claim.cubicAmbientSpan := by
  intro K _ _ n hn
  obtain ⟨a,ha,small⟩ := cubicFiveBase K n (by omega)
  have low : sharp K n (fun F _ ↦ effective F ≤ 7) :=
    toFamily (by omega) ⟨a,ha,fun F geo B hb rank ↦ small F geo rank B hb⟩
  obtain ⟨c,hc,count⟩ := join low (determinantAndSections K n)
  refine ⟨c,hc,?_⟩
  rintro F geo B hb ⟨cod,span⟩
  apply count F geo B hb
  by_cases rank : effective F ≤ 7
  · exact Or.inl rank
  exact Or.inr (((ambientSpanRecognition K n).1 F geo cod span).2 (by omega))

end DimensionGrowth
