/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantDiagonalFrame

/-! Six matrix units in the hyperplane normal to a three-cycle
recover every matrix entry using second differences of the determinant. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

def determinantCycle (k : Type) [Field k] : Mat k 3 :=
  determinantUnit k 0 1+determinantUnit k 1 2+determinantUnit k 2 0

theorem determinantField_cycleTrace (M : Mat k 3) :
    (determinantCycle k*M).trace=M 1 0+M 2 1+M 0 2 := by
  simp [determinantCycle,determinantUnit,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,Matrix.single_apply]

theorem determinantField_cycleDet : (determinantCycle k).det=1 := by
  simp [determinantCycle,determinantUnit,Matrix.det_fin_three]

def determinantCycleUnits (k : Type) [Field k] : Fin 6 → Mat k 3 :=
  ![determinantUnit k 0 0,determinantUnit k 1 1,determinantUnit k 2 2,
    determinantUnit k 0 1,determinantUnit k 1 2,determinantUnit k 2 0]

theorem determinantField_cycleUnitsTrace (s : Fin 6) :
    (determinantCycle k*determinantCycleUnits k s).trace=0 := by
  fin_cases s <;> simp [determinantField_cycleTrace,determinantCycleUnits,determinantUnit]

private def probe (X A B : Mat k 3) := (X+A+B).det-(X+A).det-(X+B).det+X.det

private def firstUnit : Matrix (Fin 3) (Fin 3) (Fin 6) := !![1,4,1;3,0,3;3,0,0]
private def secondUnit : Matrix (Fin 3) (Fin 3) (Fin 6) := !![2,5,5;2,2,5;4,4,1]
private def negativeProbe : Matrix (Fin 3) (Fin 3) Bool :=
  !![false,false,true;true,false,false;false,true,false]

private theorem probe_entry (X : Mat k 3) (i j : Fin 3) :
    probe X (determinantCycleUnits k (firstUnit i j)) (determinantCycleUnits k (secondUnit i j)) =
      if negativeProbe i j then -(X i j) else X i j := by
  fin_cases i <;> fin_cases j <;>
    simp [probe,firstUnit,secondUnit,negativeProbe,determinantCycleUnits,determinantUnit,det_fin_three] <;> ring

/-- A linear map preserving the determinant on the cycle trace
hyperplane and fixing the six available units fixes the entire
hyperplane, including its two missing degrees of freedom. -/
theorem determinantField_recoverCycleSection (S : Mat k 3 →ₗ[k] Mat k 3)
    (preserve : ∀ M,(determinantCycle k*M).trace=0 → (S M).det=M.det)
    (units : ∀ a,S (determinantCycleUnits k a)=determinantCycleUnits k a)
    (M : Mat k 3) (van : (determinantCycle k*M).trace=0) : S M=M := by
  let E := determinantCycleUnits k
  have zero (a : Fin 6) : (determinantCycle k*E a).trace=0 := determinantField_cycleUnitsTrace a
  have add (X Y : Mat k 3) (x : (determinantCycle k*X).trace=0) (y : (determinantCycle k*Y).trace=0) :
      (determinantCycle k*(X+Y)).trace=0 := by rw [mul_add,trace_add,x,y,add_zero]
  have same (a b : Fin 6) : probe (S M) (E a) (E b)=probe M (E a) (E b) := by
    have hit (X : Mat k 3) (i : Fin 6) : S X+E i=S (X+E i) := by rw [map_add,units]
    simp only [probe,hit,preserve _ (add _ _ (add _ _ van (zero a)) (zero b)),
      preserve _ (add _ _ van (zero a)),preserve _ (add _ _ van (zero b)),preserve _ van]
  ext i j
  have eq := same (firstUnit i j) (secondUnit i j)
  change probe _ _ _=probe _ _ _ at eq
  rw [probe_entry,probe_entry] at eq
  cases h : negativeProbe i j <;> simpa [h] using eq

end DimensionGrowth
