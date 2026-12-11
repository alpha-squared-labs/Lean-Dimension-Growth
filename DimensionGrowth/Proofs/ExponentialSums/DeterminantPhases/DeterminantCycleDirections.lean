/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCycleProbes

/-! After fixing the diagonal units, each edge of a directed
three-cycle may initially have either orientation. Its nonsingular
sum forces a single orientation and the product of the three
edge scalars to be one. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem determinantField_cycleDiagonalTrace (i : Fin 3) :
    (determinantCycle k*determinantUnit k i i).trace=0 := by
  fin_cases i <;> simp [determinantField_cycleTrace,determinantUnit]

theorem determinantField_cycleEdge (S : Mat k 3 →ₗ[k] Mat k 3)
    (diagonal : ∀ i,S (determinantUnit k i i)=determinantUnit k i i)
    (low : ∀ M : Mat k 3,(determinantCycle k*M).trace=0 → M.rank≤1 → (S M).rank≤1)
    (i j : Fin 3) (different : i≠j) (zero : (determinantCycle k*determinantUnit k i j).trace=0) :
    ∃ (swap : Bool) (a : k),S (determinantUnit k i j)=a • (if swap then determinantUnit k j i else determinantUnit k i j) := by
  let E := determinantUnit k
  have l : (S (E i j)).rank≤1 := low _ zero (by rw [show E i j=determinantUnit k i j from rfl,determinantField_unitTensor]; exact rank_vecMulVec_le ..)
  have r (z) : (determinantCycle k*(E i j+E z z)).trace=0 := by
    rw [mul_add,trace_add,zero,determinantField_cycleDiagonalTrace,add_zero]
  have withI : (E i j+E i i).rank≤1 := by
    simp only [E,determinantField_unitTensor,←vecMulVec_add]
    exact rank_vecMulVec_le .. 
  have withJ : (E i j+E j j).rank≤1 := by
    simp only [E,determinantField_unitTensor,←add_vecMulVec]
    exact rank_vecMulVec_le ..
  have a := low _ (r i) withI
  have b := low _ (r j) withJ
  rw [map_add,diagonal i] at a
  rw [map_add,diagonal j] at b
  rcases determinantField_crossedUnits i j different _ l a b with ⟨c,e⟩|⟨c,e⟩
  · exact ⟨false,c,e⟩
  · exact ⟨true,c,e⟩

theorem determinantField_cycleDirections (S : Mat k 3 →ₗ[k] Mat k 3)
    (diagonal : ∀ i,S (determinantUnit k i i)=determinantUnit k i i)
    (low : ∀ M : Mat k 3,(determinantCycle k*M).trace=0 → M.rank≤1 → (S M).rank≤1)
    (det : (S (determinantCycle k)).det=1) :
    ∃ (twist : Bool) (a b c : k),a*b*c=1 ∧
      (if twist then (S (determinantUnit k 0 1))ᵀ else S (determinantUnit k 0 1))=a • determinantUnit k 0 1 ∧
      (if twist then (S (determinantUnit k 1 2))ᵀ else S (determinantUnit k 1 2))=b • determinantUnit k 1 2 ∧
      (if twist then (S (determinantUnit k 2 0))ᵀ else S (determinantUnit k 2 0))=c • determinantUnit k 2 0 := by
  obtain ⟨p,a,ea⟩ := determinantField_cycleEdge S diagonal low 0 1 (by decide) (determinantField_cycleUnitsTrace (k:=k) 3)
  obtain ⟨q,b,eb⟩ := determinantField_cycleEdge S diagonal low 1 2 (by decide) (determinantField_cycleUnitsTrace (k:=k) 4)
  obtain ⟨r,c,ec⟩ := determinantField_cycleEdge S diagonal low 2 0 (by decide) (determinantField_cycleUnitsTrace (k:=k) 5)
  change (S (determinantUnit k 0 1+determinantUnit k 1 2+determinantUnit k 2 0)).det=1 at det
  rw [map_add,map_add,ea,eb,ec] at det
  obtain ⟨twist,hp,hq,hr,prod⟩ : ∃ t : Bool,p=t ∧ q=t ∧ r=t ∧ a*b*c=1 := by
    cases p <;> cases q <;> cases r <;>
      simp [determinantUnit,det_fin_three] at det <;> first
      | exact ⟨false,rfl,rfl,rfl,by linear_combination det⟩
      | exact ⟨true,rfl,rfl,rfl,by linear_combination det⟩
  subst p; subst q; subst r
  refine ⟨twist,a,b,c,prod,?_⟩
  rw [ea,eb,ec]
  cases twist <;> simp [determinantUnit,transpose_single]

end DimensionGrowth
