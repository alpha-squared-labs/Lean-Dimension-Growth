/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The opposite-scalar table of the eight-variable endpoint estimates on the eight effective
coordinates. The displacement rank conditions are geometric; the additive
character and the quadratic sums are over the original finite field. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def eightVariableOppositeCost (r : ℕ) : ℕ :=
  if r ≤ 2 then 4 else if r ≤ 4 then 1 else 0

/-- Every row, including the extra dual equation for a full even-rank
scalar sum, satisfies the arithmetic test at scale one quarter. -/
theorem eightVariableOpposite_quarter :
    ∀ a∈oppositeRankTable 8 eightVariableOppositeCost, 5*a.1-a.2≤19 := by
  intro a mem
  rcases oppositeRankTable_mem mem with rfl | ⟨r,f,pos,lim,par,rfl⟩
  · norm_num
  · interval_cases r <;> cases f <;> norm_num [eightVariableOppositeCost] at *
    exact (by decide : ¬ Even 3) par

/-- A uniform complexity bound for all the opposite-scalar rows of `Claim.ternaryQuadricsOrRankOneSection`.
Only the two low-rank loci have to be estimated on the geometric
displacement space. The amplitude constant is two. -/
theorem eightVariable_oppositeRows :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 8) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → effective F=8 →
      ψ≠1 → ringChar k≠2 →
      codimAtLeast {h | (hessian (geometric F) h).rank≤2} 4 →
      codimAtLeast {h | (hessian (geometric F) h).rank≤4} 1 →
      rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
        (oppositeRankTable 8 eightVariableOppositeCost) b 2 := by
  obtain ⟨b,_,use⟩ := oppositeCubic_rankRows quadraticAndScalarSums_proved 8 eightVariableOppositeCost
    (fun r _ ↦ by unfold eightVariableOppositeCost; split <;> first | decide | split <;> decide)
  refine ⟨b,?_⟩
  intro k _ _ _ _ F ψ hom eff nt odd low mid
  have costs (r : ℕ) : codimAtLeast {h | h∉(⊥ : Submodule (Alg k) (Vec (Alg k) 8)) ∧
      (hessian (geometric F) h).rank=r} (eightVariableOppositeCost r) := by
    unfold eightVariableOppositeCost
    split_ifs with two four
    · exact codim_subset (fun _ h ↦ h.2.le.trans two) low le_rfl
    · exact codim_subset (fun _ h ↦ h.2.le.trans four) mid le_rfl
    · exact Or.inr ⟨by decide,(affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)⟩
  let φ := algebraMap k (Alg k)
  have origin (h : Vec k 8) : geomGrid (⊥ : Submodule (Alg k) (Vec (Alg k) 8)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),
      fun eq ↦ by ext; simp [eq,extendVec]⟩
  simpa only [origin] using use k F ψ ⊥ hom eff nt odd costs

end DimensionGrowth
