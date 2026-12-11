/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilResultant
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputChart

/-! At each place choose the largest coordinate of w on H, then the
largest minor with that column of the binary quotient. This also
controls the original Plücker coordinates of T=ker(w|H). -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Symmetric Hessian matrices of the form [[0,u],[u,v]]. -/
def sharedRootMatrix : Matrix (Fin 3) (Fin 2) k := !![0,0;1,0;0,1]

theorem sharedRootMatrix_minor (T : Mat k 2) :
    binaryOutputPairMinor (binarySymmetricChange T*sharedRootMatrix) 0 1=(T 1 0)^2*T.det := by
  rw [binaryOutputPairMinor_formula]
  simp [sharedRootMatrix,Matrix.mul_apply,binarySymmetricChange,Fin.sum_univ_three,Matrix.det_fin_two]
  ring

/-- A pair of chart columns with the first column maximizing the
second coordinate. By the two-dimensional Plücker relation, its
minor controls every pair, also at a nonarchimedean place. -/
theorem sharedRootChart_choose [Nonempty (Fin n)] (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c)
    (cost : IsNonarchimedean v ∨ 2 ≤ c) (z w : Vec k n) :
    ∃ r s : Fin n, (∀ i, v (w i) ≤ v (w r)) ∧
      ∀ i j, v (z i*w j-z j*w i) ≤ c*v (z r*w s-z s*w r) := by
  let d (i j : Fin n) := z i*w j-z j*w i
  obtain ⟨r,hr⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (w i))
  obtain ⟨s,hs⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (d r j))
  have wh (i) : v (w i) ≤ v (w r) := (Finite.le_ciSup (fun j ↦ v (w j)) i).trans_eq hr.symm
  have dh (i) : v (d r i) ≤ v (d r s) := (Finite.le_ciSup (fun j ↦ v (d r j)) i).trans_eq hs.symm
  refine ⟨r,s,wh,fun i j ↦ ?_⟩
  by_cases zero : w r=0
  · have van (i) : w i=0 := v.eq_zero.mp (le_antisymm (by simpa only [zero,map_zero] using wh i) (v.nonneg _))
    simp [van]
  have rel : w r*d i j=w i*d r j-w j*d r i := by dsimp [d]; ring
  have product (i j) : v (w i*d r j) ≤ v (w r)*v (d r s) := by
    rw [map_mul]; exact mul_le_mul (wh i) (dh j) (v.nonneg _) (v.nonneg _)
  have bound := binaryChart_subBound v hc cost _ _ (product i j) (product j i)
  rw [←rel,map_mul] at bound
  exact le_of_mul_le_mul_left (bound.trans_eq (by ring)) (v.pos zero)

theorem sharedRootChart_pairMinor (a w : Vec k n) (p : Fin n) (j : Fin 2 → Fin n) :
    rowMinor (Matrix.of ![a,w]) j=
      a (j 0)*(w (j 1)-(a (j 1)/a p)*w p)-a (j 1)*(w (j 0)-(a (j 0)/a p)*w p) := by
  simp [rowMinor,Matrix.det_fin_two,div_eq_mul_inv]
  ring

end DimensionGrowth
