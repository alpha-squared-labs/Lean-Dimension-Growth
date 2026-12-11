/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearNormalBase
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearNormalQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction

/-! Reduction of `Claim.maximalLinearComponent` in the original projective height. For six or
more outputs the classification by a line and a possible isolated
point uses the whole geometric base. In the remaining two effective
ranks the already counted bases are removed. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- The base types left by `Claim.finiteFourNormalBase`, `Claim.planeInBase`,
`Claim.skewLinesOrConic`, `Claim.lineAndIsolatedPoints` and `Claim.singleLineSurfaceImage`. At
five outputs the rank-one conic clause of `Claim.skewLinesOrConic` also applies under the fixed
singular codimension hypothesis. -/
@[expose] def maximalLinearRemainingBase {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f) : Prop :=
  M.base.Infinite ∧ ¬containsPlane M.base ∧ ¬lineAndPoints M.base ∧ ¬singleLine M.base ∧
    ((f=4 ∧ ¬twoSkew M.base) ∨ (f=5 ∧ ¬M.vanishesOnPlaneConic 1))

/-- The bound for a maximal linear singular component reduces to the original-height estimate for
the remaining four- and five-output systems. The cubic and the coordinates in the point count stay
over the given number field. -/
theorem maximalLinearComponent_iff_remainingBases
    (small : Claim.basesThroughFive) (finite : Claim.finiteFourNormalBase)
    (plane : Claim.planeInBase) (skew : Claim.skewLinesOrConic)
    (points : Claim.lineAndIsolatedPoints) (line : Claim.singleLineSurfaceImage) :
    Claim.maximalLinearComponent ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ withNormal F 4 (fun _ ↦ maximalLinearRemainingBase)) := by
  constructor
  · intro claim K _ _ n
    refine (claim K n).monoFamily ?_
    rintro F _ _ ⟨cod,f,M,model,rem⟩
    have rank := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod M model
    have size := effective_le_variables F
    rcases rem.2.2.2.2 with ⟨four,_⟩|⟨five,_⟩ <;>
      exact ⟨by omega,cod,quaternaryNormal_spanCase (by omega) cod M model⟩
  · intro rem K _ _ n
    apply ((small K n).union ((finite K n).1.union ((plane K n).1.union
      (((skew K n).withEpsilon).union ((points K n).union ((line K n).1.union (rem K n))))))).monoFamily
    rintro F _ geo ⟨_,cod,span⟩
    obtain ⟨f,M,model,rank⟩ := maximalLinear_normalModel geo cod span
    by_cases low : f≤3
    · exact Or.inl (by omega)
    right
    by_cases fin : M.base.Finite
    · exact Or.inl ⟨f,M,model,fin⟩
    right
    by_cases hasPlane : containsPlane M.base
    · exact Or.inl ⟨cod,f,M,model,hasPlane⟩
    right
    by_cases extra : lineAndPoints M.base
    · exact Or.inr (Or.inl ⟨cod,f,M,model,Or.inl extra⟩)
    by_cases single : singleLine M.base
    · exact Or.inr (Or.inr (Or.inl ⟨cod,f,M,model,single⟩))
    have cap : f < 6 := lt_of_not_ge (fun six ↦ (manyQuaternary_base_cases M six).elim fin
      (fun cases ↦ cases.elim extra single))
    rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
    · by_cases pair : twoSkew M.base
      · exact Or.inl (Or.inl ⟨M,model,pair⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨cod,4,M,model,fin,hasPlane,extra,single,Or.inl ⟨rfl,pair⟩⟩))
    · by_cases conic : M.vanishesOnPlaneConic 1
      · exact Or.inl (Or.inr ⟨M,model,Or.inr ⟨cod,conic⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨cod,5,M,model,fin,hasPlane,extra,single,Or.inr ⟨rfl,conic⟩⟩))

end DimensionGrowth
