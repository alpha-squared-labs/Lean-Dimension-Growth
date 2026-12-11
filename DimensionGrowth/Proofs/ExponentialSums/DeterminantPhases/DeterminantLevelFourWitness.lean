/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantLevelFourMask
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedTrace
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.Separable

/-! An invertible displacement in a ternary trace hyperplane, and a
frequency with three distinct nonzero geometric eigenvalues. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Every ternary matrix trace hyperplane contains an invertible
matrix. An off-diagonal normal entry permits a transvection; a diagonal
normal is orthogonal to the cyclic permutation matrix. -/
theorem ternaryTraceHyperplane_invertible (N : Mat k 3) : ∃ H : Mat k 3, (N*H).trace=0 ∧ H.det≠0 := by
  classical
  by_cases off : ∃ i j : Fin 3, i≠j ∧ N i j≠0
  · obtain ⟨i,j,ij,entry⟩ := off
    let c := -N.trace/(N i j)
    let S := Matrix.single j i c
    have nil : S*S=0 := Matrix.single_mul_single_of_ne c j i j ij c
    have inv : (1+S)*(1-S)=1 := by rw [mul_sub,add_mul,add_mul,mul_one,mul_one,one_mul,nil,add_zero]; abel
    refine ⟨1+S,?_,fun singular ↦ ?_⟩
    · rw [mul_add,mul_one,trace_add,show (N*S).trace=c*N i j from by simp [S,trace_mul_single]; exact mul_comm ..,
        show c*N i j= -N.trace from div_mul_cancel₀ _ entry,add_neg_cancel]
    · exact zero_ne_one (by simpa only [det_mul,singular,zero_mul,det_one] using congrArg Matrix.det inv)
  · have diag : N=Matrix.diagonal (fun i ↦ N i i) := by
      ext i j
      by_cases e : i=j
      · subst j; simp
      · rw [diagonal_apply_ne _ e]
        exact not_ne_iff.mp (fun nz ↦ off ⟨i,j,e,nz⟩)
    let H : Mat k 3 := !![0,1,0;0,0,1;1,0,0]
    refine ⟨H,?_,?_⟩
    · conv_lhs => rw [diag]
      simp [H,Matrix.trace,Matrix.diag,Fin.sum_univ_three]
    · simp [H,Matrix.det_fin_three]

/-- The eight-dimensional geometric frame is the full trace
hyperplane. It therefore contains a displacement with invertible
matrix and admits a frequency for which the universal mask is nonzero. -/
theorem determinantLevelFour_nonzeroWitness [Infinite k] [NeZero (3:k)]
    (U : Vec k 8 →ₗ[k] Mat k 3) (inj : Function.Injective U) (N : Mat k 3) (nz : N≠0)
    (orth : ∀ h, (N*U h).trace=0) :
    ∃ (h : Vec k 8) (A : Mat k 3), determinantLevelFourMask (U h) A≠0 := by
  let T : Mat k 3 →ₗ[k] k := {
    toFun := fun M ↦ (N*M).trace
    map_add' := by intro A B; simp [mul_add]
    map_smul' := by intro c A; simp }
  have nt : T≠0 := by
    intro nil
    apply nz
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro X
    rw [zero_mul,trace_zero]
    exact DFunLike.congr_fun nil X
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nt
  have nine : finrank k (Mat k 3)=9 := by rw [Module.finrank_matrix]; simp
  have range : U.range=T.ker := Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨h,rfl⟩; exact orth h)
    (by rw [LinearMap.finrank_range_of_inj inj,finrank_fin_fun]; omega)
  obtain ⟨H,inH,invert⟩ := ternaryTraceHyperplane_invertible N
  obtain ⟨h,rfl⟩ : H∈U.range := range ▸ inH
  let g := Infinite.natEmbedding k
  let a (i : Fin 3) : k := g (i.val+1)-g 0
  have injectRL : Function.Injective a := by
    intro i j eq
    have h := congrArg (·+g 0) eq
    simp only [a,sub_add_cancel] at h
    exact Fin.ext (Nat.add_right_cancel (g.injective h))
  have diag : (Matrix.diagonal a).det≠0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ eq ↦ Nat.succ_ne_zero i.val (g.injective (sub_eq_zero.mp eq))
  let A := (Matrix.diagonal a)*(U h)⁻¹
  have eq : A*U h=Matrix.diagonal a := by
    rw [show A=(Matrix.diagonal a)*(U h)⁻¹ from rfl,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr invert),mul_one]
  refine ⟨h,A,determinantLevelFourMask_of_separable _ _ (by rw [←det_mul,eq]; exact diag) ?_⟩
  rw [eq,Matrix.charpoly_diagonal]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr injectRL

end DimensionGrowth
