/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.StdBasis

/-! Trace and weight zero for an endomorphism permuting finitely many
one-dimensional complex spaces, in bases with unitary transition scalars. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Deligne
variable {I : Type*} (p : Equiv.Perm I) (c : I → ℂ)

def weightedPermutation : Module.End ℂ (I → ℂ) where
  toFun f x := c x * f (p x)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

theorem weightedPermutation_trace [Fintype I] [DecidableEq I] :
    LinearMap.trace ℂ _ (weightedPermutation p c) = ∑ x : I, if p x = x then c x else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I)]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change c x * Pi.single (M := fun _ : I ↦ ℂ) x (1:ℂ) (p x) = _
  by_cases h : p x = x <;> simp [h]

/-- The sum of the coordinate norms of a nonzero eigenvector is positive
and is preserved by permuting coordinates and multiplying by unit scalars. -/
theorem weightedPermutation_root_norm [Fintype I] (unit : ∀ x, ‖c x‖ = 1)
    {α : ℂ} (root : α ∈ (weightedPermutation p c).charpoly.roots) : ‖α‖ = 1 := by
  classical
  have eig := (Module.End.hasEigenvalue_iff_isRoot_charpoly (weightedPermutation p c) α).mpr
    ((Polynomial.mem_roots (weightedPermutation p c).charpoly_monic.ne_zero).mp root)
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  have eq (x : I) : ‖α‖ * ‖v x‖ = ‖v (p x)‖ := by
    have hx : c x * v (p x) = α * v x := congrFun hv.apply_eq_smul x
    simpa only [norm_mul,unit,one_mul] using (congrArg norm hx).symm
  have some : ∃ x, v x ≠ 0 := by
    by_contra! h
    exact hv.2 (funext h)
  obtain ⟨x,hx⟩ := some
  have pos : 0 < ∑ y : I, ‖v y‖ :=
    Finset.sum_pos' (fun _ _ ↦ norm_nonneg _) ⟨x,Finset.mem_univ _,norm_pos_iff.mpr hx⟩
  have fixed : ‖α‖ * (∑ y : I, ‖v y‖) = ∑ y : I, ‖v y‖ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl (fun y _ ↦ eq y)).trans (Equiv.sum_comp p (fun y ↦ ‖v y‖))
  exact (mul_eq_right₀ pos.ne').mp fixed

end DimensionGrowth.Deligne
