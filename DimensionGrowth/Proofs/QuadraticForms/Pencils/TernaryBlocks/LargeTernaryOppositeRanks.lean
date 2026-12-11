/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositePolar

/-! Opposite-scalar polar rank in the original coordinates of the count for a large ternary
quadratic block. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth
variable {k : Type} [Field k] {m n : ℕ}

/-- The three mixed normal columns in the Hessian at shift (d,p).
The derivative of the transverse quadric enters only the y column. -/
@[expose] def largeTernaryMixedColumns (M : Mat k m) (B : Fin m → Poly k 3)
    (d : Vec k m) (p : Vec k 3) : Matrix (Fin m) (Fin 3) k :=
  Matrix.of fun i j ↦ (if j=0 then 2*(M *ᵥ d) i else 0)+jacobian B p i j

/-- If the normal y-displacement is nonzero the original Hessian has
rank at least m. On the hyperplane y=0 it contains at least twice the
rank of the three explicit mixed columns, even in the presence of vertices. -/
theorem largeTernary_displacementRanks [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (R : Vec k n →ₗ[k] (Vec k m × Vec k 3))
    (onto : Function.Surjective R) (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0)
    (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ z,eval z F=quadricZeroCentreModel M B (fun t ↦ eval t C) (R z).1 (R z).2)
    (h : Vec k n) :
    ((R h).2 0≠0 → m≤(hessian F h).rank) ∧
    ((R h).2 0=0 → 2*(largeTernaryMixedColumns M B (R h).1 (R h).2).rank≤(hessian F h).rank) := by
  obtain ⟨J,right⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (z) : R (J z)=z := DFunLike.congr_fun right z
  let A : Matrix (Fin (m+3)) (Fin n) k := Fin.append
    (fun i : Fin m ↦ J (Pi.single i 1,0)) (fun j : Fin 3 ↦ J (0,Pi.single j 1))
  let H := hessian F h
  let W := A*H*Aᵀ
  let x : Fin m → Fin (m+3) := Fin.castAdd 3
  let t : Fin 3 → Fin (m+3) := Fin.natAdd m
  have first (i) : A (x i)=J (Pi.single i 1,0) := Fin.append_left ..
  have last (j) : A (t j)=J (0,Pi.single j 1) := Fin.append_right ..
  have entry (i j) : W i j=A i ⬝ᵥ H *ᵥ A j := by rw [dotProduct_mulVec]; rfl
  have cap : W.rank≤H.rank := (rank_mul_le_left (A*H) Aᵀ).trans (rank_mul_le_right A H)
  have tangent (i) : (R (A (x i))).2=0 := (first i ▸ congrArg Prod.snd (split _))
  have row (i j) := largeTernary_tangentHessian hom R M sym B bh C ch model (A (x i)) (tangent i) h (A j)
  have block : W.submatrix x x=(2*(R h).2 0) • M := by
    ext i j
    change W (x i) (x j)=_
    rw [entry,row,first,first,split,split]
    simp [Matrix.smul_apply,smul_eq_mul]
  have cross : W.submatrix x t=largeTernaryMixedColumns M B (R h).1 (R h).2 := by
    ext i j
    change W (x i) (t j)=_
    rw [entry,row,first,last,split,split]
    by_cases zero : j=0 <;> simp [largeTernaryMixedColumns,zero,eq_comm,smul_eq_mul]
  constructor
  · intro nz
    have lower := W.rank_submatrix_le x x
    rw [block,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (NeZero.ne _) nz)),
      rank_of_det_ne_zero det] at lower
    simpa only [Fintype.card_fin] using lower.trans cap
  · intro zero
    have null : W.submatrix x x=0 := by rw [block,zero,mul_zero,zero_smul]
    have bound := MovingEightOpposite.bordered_rank W
      (by simp only [W,IsSymm,transpose_mul,transpose_transpose,show Hᵀ=H from hessian_isSymm F h,Matrix.mul_assoc])
      x t (Fin.elim0 : Fin 0 → Fin (m+3)) (fun i j ↦ congrFun (congrFun null i) j) (fun _ j ↦ Fin.elim0 j)
    rw [cross] at bound
    exact (Nat.le_add_right ..).trans (bound.trans cap)

end DimensionGrowth
