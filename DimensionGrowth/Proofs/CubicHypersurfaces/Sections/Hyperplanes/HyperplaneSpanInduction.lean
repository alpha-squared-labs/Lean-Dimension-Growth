/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSingularRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveWidthCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The count when a maximal singular component spans a hyperplane in the original number-field
height. The only residual counts have eight effective variables and two or three vertex
directions. The multiple defining a short vertex may depend on the ambient dimension. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem hyperplaneSpan_of_shortFreeCounts (hilbert : Claim.quadraticIdealOfSpan)
    (small : Claim.basesThroughFive) (low : Claim.lowDimensionalCubics)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction)
    (boxes : Claim.boxesAndGrid)
    (count : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n → n≤11 →
      ∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
        spanCase F 1 ∧ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B))) : Claim.hyperplaneSpan := by
  intro K _ _ n
  have rankEight : withEpsilon K n (fun F _ ↦ effective F=8 ∧ singularCodim F 3 ∧ spanCase F 1) := by
    by_cases below : n<8
    · intro ε _
      refine ⟨1,one_pos,?_⟩
      rintro F _ _ _ ⟨rank,_⟩
      have bound := effective_le_variables F
      omega
    have initial (d : ℕ) (lo : 1≤d) (hi : d≤7) : withEpsilon K (d+2) (fun _ _ ↦ True) :=
      fun ε pos ↦ cubicEstimate_of_variety ((low K (d+1) ε pos).monoFamily (fun _ eq ↦ eq ▸ ⟨lo,hi⟩))
    by_cases eight : n=8
    · subst n
      exact (initial 6 (by decide) (by decide)).monoFamily fun _ _ _ _ ↦ trivial
    obtain ⟨a,rfl⟩ : ∃ a, n=8+a := ⟨n-8,by omega⟩
    let family (G : Poly K 8) := effective G=8 ∧ singularCodim G 3 ∧ spanCase G 1
    have lift := ind K 8 1 family (by decide) ((initial 7 (by decide) le_rfl).monoFamily fun _ _ _ _ ↦ trivial)
    apply (lift ?_ a (by omega)).monoFamily
    · intro F _ geo member
      exact (hyperplaneSpan_effectivePresentation F geo).mp member
    intro j hj
    let N := 8+j+1
    have hn : 10≤N := by dsimp [N]; omega
    have reduced : ∃ M≥(1:ℝ), withEpsilon K N (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
        spanCase F 1 ∧ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
      by_cases many : 12≤N
      · obtain ⟨M,one,estimate⟩ := eightEffective_largeAmbient_shortFree boxes K N many
        exact ⟨M,one,estimate.monoFamily fun _ _ _ h ↦ ⟨h.1,h.2.2.2⟩⟩
      exact count K N hn (by omega)
    obtain ⟨M,one,estimate⟩ := reduced
    refine ⟨M,zero_lt_one.trans_le one,((strong K N).union estimate).monoFamily ?_⟩
    rintro F B geo ⟨present,free⟩
    by_cases high : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl ⟨by omega,high⟩
    obtain ⟨rank,cod,span⟩ := (hyperplaneSpan_effectivePresentation F geo).mpr present
    exact Or.inr ⟨rank,cod,span,le_of_not_ge high,free⟩
  apply ((small K n).union rankEight).monoFamily
  rintro F _ geo ⟨cod,span⟩
  have bound := hyperplaneSpan_effective_le_eight hilbert geo cod span
  rcases Nat.lt_or_eq_of_le bound with below | eight
  · exact Or.inl (by omega)
  · exact Or.inr ⟨eight,cod,span⟩

end DimensionGrowth
