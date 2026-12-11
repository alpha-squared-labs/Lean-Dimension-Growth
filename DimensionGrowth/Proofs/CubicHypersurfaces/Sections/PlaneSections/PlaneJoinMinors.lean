/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagBorderHeight
import Mathlib.Algebra.Order.AbsoluteValue.Int

/-! Ordered Plücker minors of the map `(u,v) ↦ (u+v,u)`. Each place
uses the largest minor of each source frame. The two pivot changes
contribute their determinants exactly, even when one frame is empty. -/

public noncomputable section
open Matrix Height
namespace DimensionGrowth

variable {k α β ν : Type} [Field k] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ν]

private theorem joinFrame_local (v : AbsoluteValue k ℝ) (A : Matrix α ν k) (B : Matrix β ν k)
    (na : rowMinor A ≠ 0) (nb : rowMinor B ≠ 0) (c : α ⊕ β → ν ⊕ ν) :
    let m := rowMinor (fromBlocks A A B 0) c
    let t := (⨆ i, v (rowMinor A i)) * ⨆ j, v (rowMinor B j)
    v m ≤ ((Fintype.card (α ⊕ β)).factorial:ℝ)*t ∧ (IsNonarchimedean v → v m ≤ t) := by
  classical
  obtain ⟨P,X,ea,pa,xa⟩ := localGrassmannFrame v A na
  obtain ⟨Q,Y,eb,qb,yb⟩ := localGrassmannFrame v B nb
  let M : Matrix (α ⊕ β) (ν ⊕ ν) k := fromBlocks X X Y 0
  have factor : fromBlocks A A B 0 = fromBlocks P 0 0 Q * M := by
    simp [M,fromBlocks_multiply,ea,eb]
  have ones (i j) : v (M i j) ≤ 1 := by
    rcases i with i | i <;> rcases j with j | j
    · exact xa i j
    · exact xa i j
    · exact yb i j
    · simp [M]
  have term (σ : Equiv.Perm (α ⊕ β)) :
      v (Equiv.Perm.sign σ • ∏ i, (M.submatrix id c) (σ i) i) ≤ 1 := by
    rw [v.map_units_int_smul,map_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) (fun i _ ↦ ones _ (c i))).trans_eq Finset.prod_const_one
  have arch : v (rowMinor M c) ≤ ((Fintype.card (α ⊕ β)).factorial:ℝ) := by
    rw [rowMinor,Matrix.det_apply]
    exact (v.sum_le _ _).trans ((Finset.sum_le_sum (fun σ _ ↦ term σ)).trans_eq
      (by simp [Fintype.card_perm]))
  have fin (hna : IsNonarchimedean v) : v (rowMinor M c) ≤ 1 := by
    rw [rowMinor,Matrix.det_apply]
    exact hna.apply_sum_univ_le.trans (ciSup_le term)
  dsimp only
  rw [factor,rowMinor_mul_left,det_fromBlocks_zero₂₁,map_mul,map_mul,pa,qb]
  have nn := mul_nonneg (Real.iSup_nonneg_of_nonnegHomClass v (rowMinor A))
    (Real.iSup_nonneg_of_nonnegHomClass v (rowMinor B))
  exact ⟨(mul_le_mul_of_nonneg_left arch nn).trans_eq (mul_comm ..),
    fun hna ↦ mul_le_of_le_one_right nn (fin hna)⟩

/-- At finite places the change has cost one. The archimedean factorial
is raised to the absolute degree of the field carrying the frames. -/
theorem joinFrame_height [NumberField k] (A : Matrix α ν k) (B : Matrix β ν k)
    (na : rowMinor A ≠ 0) (nb : rowMinor B ≠ 0) :
    mulHeight (rowMinor (fromBlocks A A B 0)) ≤
      ((Fintype.card (α ⊕ β)).factorial:ℝ)^Module.finrank ℚ k *
        (mulHeight (rowMinor A) * mulHeight (rowMinor B)) := by
  classical
  let z (ij : (α → ν) × (β → ν)) := rowMinor A ij.1 * rowMinor B ij.2
  obtain ⟨a,ha⟩ := Function.ne_iff.mp na
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nb
  let _ : Nonempty (α → ν) := ⟨a⟩
  let _ : Nonempty (β → ν) := ⟨b⟩
  have nz : z ≠ 0 := fun h ↦ mul_ne_zero ha hb (congrFun h (a,b))
  have key (v : AbsoluteValue k ℝ) :
      (⨆ i, v (rowMinor A i)) * (⨆ j, v (rowMinor B j)) ≤ ⨆ j, v (z j) := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ v (rowMinor A i))
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ v (rowMinor B j))
    rw [← hi,← hj,← map_mul]
    exact Finite.le_ciSup (fun t ↦ v (z t)) (i,j)
  let c : ℝ := (Fintype.card (α ⊕ β)).factorial
  have glob := height_of_placeBounds (rowMinor (fromBlocks A A B 0)) nz (C := c)
    (by dsimp [c]; exact_mod_cast Nat.factorial_pos _)
    (fun v t ↦ (joinFrame_local v A B na nb t).1.trans (mul_le_mul_of_nonneg_left (key v) (Nat.cast_nonneg _)))
    (fun v hn t ↦ ((joinFrame_local v A B na nb t).2 hn).trans (key v))
  have zh : mulHeight z = mulHeight (rowMinor A) * mulHeight (rowMinor B) := mulHeight_fun_mul_eq na nb
  rwa [NumberField.totalWeight_eq_finrank,zh] at glob

private def joinFrameOrder (α β γ : Type) :
    (α ⊕ β ⊕ γ) ⊕ α ≃ (α ⊕ β) ⊕ (α ⊕ γ) where
  toFun := Sum.elim (Sum.elim (fun a ↦ .inr (.inl a))
    (Sum.elim (fun b ↦ .inl (.inr b)) (fun g ↦ .inr (.inr g)))) (fun a ↦ .inl (.inl a))
  invFun := Sum.elim (Sum.elim (fun a ↦ .inr a) (fun b ↦ .inl (.inr (.inl b))))
    (Sum.elim (fun a ↦ .inl (.inl a)) (fun g ↦ .inl (.inr (.inr g))))
  left_inv := by rintro ((a | (b | g)) | a) <;> rfl
  right_inv := by rintro ((a | b) | (a | g)) <;> rfl

omit [Fintype ν] in
/-- In bases adapted to the intersection, the products of every sum
minor and every intersection minor occur among the ordered minors
of the doubled frame. A shear removes the repeated intersection rows. -/
theorem sumInf_minor_of_joinFrame {γ : Type} [Fintype γ] [DecidableEq γ]
    (x : Matrix α ν k) (y : Matrix β ν k) (z : Matrix γ ν k)
    (i : α ⊕ β ⊕ γ → ν) (j : α → ν) :
    ∃ c, rowMinor (fromBlocks (fromRows x y) (fromRows x y) (fromRows x z) 0) c =
      rowMinor (fromRows x (fromRows y z)) i * rowMinor x j := by
  classical
  let e := joinFrameOrder α β γ
  let c₀ : (α ⊕ β ⊕ γ) ⊕ α → ν ⊕ ν := Sum.elim (Sum.inl ∘ i) (Sum.inr ∘ j)
  refine ⟨c₀ ∘ e.symm,?_⟩
  let M := fromBlocks (fromRows x y) (fromRows x y) (fromRows x z) (0 : Matrix (α ⊕ γ) ν k)
  let A := (fromRows x (fromRows y z)).submatrix id i
  let C := fromRows (0 : Matrix α α k) (fromRows (y.submatrix id j) (0 : Matrix γ α k))
  let D := x.submatrix id j
  let T : Matrix α (α ⊕ β ⊕ γ) k := fromCols 1 0
  have select (H : Matrix (α ⊕ β ⊕ γ) α k) : T*H = H.submatrix Sum.inl id := by
    ext a b
    simp [T,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  have selA : T*A = A.submatrix Sum.inl id := by
    ext a b
    simp [T,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  have selC : T*C = 0 := (select C).trans rfl
  have eq : (M.submatrix id (c₀ ∘ e.symm)).submatrix e e =
      fromBlocks 1 0 T 1 * fromBlocks A C 0 D := by
    simp only [fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,selA,selC]
    ext a b
    simp only [submatrix_apply,id_eq,Function.comp_apply,Equiv.symm_apply_apply]
    rcases a with (a | (v | g)) | a <;> rcases b with u | w <;> rfl
  change (M.submatrix id (c₀ ∘ e.symm)).det = A.det * D.det
  rw [← det_submatrix_equiv_self e,eq,det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁]
  simp

end DimensionGrowth
