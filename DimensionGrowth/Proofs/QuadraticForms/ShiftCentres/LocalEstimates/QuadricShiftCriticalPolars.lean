/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftActive
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! At a nonzero critical normal parameter the active polars factor
through a binary quotient. They detect the square of each nonzero
direction of that quotient. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- A nonzero isotropic vector for a symmetric matrix of rank at most
two cuts a hyperplane on which the bilinear form vanishes, provided its
image under the matrix is nonzero. -/
theorem lowHessian_crossHyperplane (M : Mat k n) (sym : M.IsSymm) (low : M.rank ≤ 2)
    (s : Vec k n) (isotropic : s ⬝ᵥ (M *ᵥ s) = 0) (active : M *ᵥ s ≠ 0) :
    let K := (dotProductEquiv k (Fin n) (M *ᵥ s)).ker
    ∀ x ∈ K, ∀ z ∈ K, z ⬝ᵥ (M *ᵥ x) = 0 := by
  intro K
  let D := restrictedMatrixRadical M K
  have ds : s ∈ D := (mem_restrictedMatrixRadical M K s).mpr
    ⟨(dotProduct_comm _ _).trans isotropic,fun z hz ↦ (dotProduct_comm _ _).trans hz⟩
  have positive : 0 < finrank k (D.map M.mulVecLin) :=
    (finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨⟨_,Submodule.mem_map_of_mem ds⟩,fun h ↦ active (congrArg Subtype.val h)⟩
  have rank := restrictedMatrix_rank_lower M sym K
  change finrank k K-finrank k D+2*finrank k (D.map M.mulVecLin) ≤ M.rank at rank
  have same : finrank k K ≤ finrank k D := by omega
  have eq : D=K := Submodule.eq_of_le_of_finrank_le inf_le_left same
  intro x hx
  exact ((mem_restrictedMatrixRadical M K x).mp (show x ∈ D from eq ▸ hx)).2

/-- A three-dimensional faithful space of symmetric forms sharing a
codimension-two kernel detects every vector off that kernel. The other
two entries of a binary symmetric matrix cannot separate three independent
forms if the first diagonal entry vanishes identically. -/
theorem criticalBinaryPolars_detect [Infinite k] [NeZero (2:k)] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (full : effective F=n) (A J : Submodule k (Vec k n))
    (active : 3 ≤ finrank k A) (binary : finrank k J+2=n)
    (ann : ∀ a ∈ A, J ≤ (hessian F a).mulVecLin.ker)
    (w : Vec k n) (outside : w ∉ J) :
    ∃ a ∈ A, w ⬝ᵥ (hessian F a *ᵥ w) ≠ 0 := by
  classical
  by_contra! diag
  let D := J ⊔ k ∙ w
  have size : finrank k D = finrank k J+1 := Submodule.finrank_sup_span_singleton outside
  obtain ⟨v,off⟩ := SetLike.exists_notMem_of_ne_top D (fun eq ↦ by rw [eq,finrank_top,finrank_fin_fun] at size; omega)
  have top : D ⊔ k ∙ v = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Submodule.finrank_sup_span_singleton off,finrank_fin_fun,size]
    omega)
  let B (x y : Vec k n) := (dotProductEquiv k (Fin n) (hessian F x *ᵥ y)).comp A.subtype
  let L := (B w v).prod (B v v)
  have entry (a : A) (x y : Vec k n) : B x y a = x ⬝ᵥ hessian F a.val *ᵥ y :=
    (dotProduct_comm _ _).trans (cubicHessian_triple_swap hom a.val x y).symm
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro a h
    let M := hessian F a.val
    have sym : M.IsSymm := hessian_isSymm F _
    have entries : w ⬝ᵥ M *ᵥ v = 0 ∧ v ⬝ᵥ M *ᵥ v = 0 :=
      ⟨(entry a w v).symm.trans (congrArg Prod.fst h),(entry a v v).symm.trans (congrArg Prod.snd h)⟩
    have cover (U : Submodule k (Vec k n)) (initial : J ≤ U) (hw : w ∈ U) (hv : v ∈ U) : ⊤ ≤ U := by
      rw [←top]
      exact sup_le (sup_le initial ((Submodule.span_singleton_le_iff_mem ..).mpr hw))
        ((Submodule.span_singleton_le_iff_mem ..).mpr hv)
    have kill (b : Vec k n) (wb : w ⬝ᵥ M *ᵥ b = 0) (vb : v ⬝ᵥ M *ᵥ b = 0) : M *ᵥ b = 0 := by
      let Z := (dotProductEquiv k (Fin n) (M *ᵥ b)).ker
      have all : ⊤ ≤ Z := cover Z (fun u hu ↦ by
        change (M *ᵥ b) ⬝ᵥ u = 0
        rw [dotProduct_comm,sym.dotProduct_mulVec_comm,show M *ᵥ u = 0 from ann a a.property hu,dotProduct_zero])
        ((dotProduct_comm _ _).trans wb) ((dotProduct_comm _ _).trans vb)
      exact dotProduct_eq_zero _ fun x ↦ all (Submodule.mem_top (x := x))
    have kernel : ⊤ ≤ M.mulVecLin.ker := cover _ (ann a a.property)
      (kill w (diag a a.property) (sym.dotProduct_mulVec_comm.trans entries.1)) (kill v entries.1 entries.2)
    have z : cubicHessianMap F a = 0 := by
      rw [cubicHessianMap_apply hom]
      ext i j
      have col : M *ᵥ Pi.single j 1 = 0 := kernel (Submodule.mem_top (x := Pi.single j 1))
      simpa [M] using congrFun col i
    have rk : effective F + finrank k (cubicHessianMap F).ker = n := by
      rw [cubicHessianMap_ker hom]
      exact (vertex_kernel_rank F).2
    have trivial : (cubicHessianMap F).ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact Subtype.ext (show a.val ∈ (⊥ : Submodule k (Vec k n)) from trivial ▸ (show a.val ∈ (cubicHessianMap F).ker from z))))
  have small := LinearMap.finrank_le_finrank_of_injective (f := L) inj
  rw [Module.finrank_prod,finrank_self,one_add_one_eq_two] at small
  omega

end DimensionGrowth
