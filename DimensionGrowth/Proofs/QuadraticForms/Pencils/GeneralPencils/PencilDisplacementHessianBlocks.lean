/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeBlock
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame

/-! The original Hessian restricted to the tangential variables,
and its normal cross block at a tangential displacement. Both statements
apply directly in the residue field, with any vertex. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] {m n : ℕ}

private theorem pairing (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (model : ∀ z,eval z F=quad (P.matrix (R z).2) (R z).1+
      dot (fun i ↦ eval (R z).2 (P.b i)) (R z).1+eval (R z).2 P.C) (z x y : Vec k n)
    (hx : (R x).2=0) (hy : (R y).2=0) :
    x ⬝ᵥ (hessian F z) *ᵥ y=2*((R x).1 ⬝ᵥ (P.matrix (R z).2) *ᵥ (R y).1) := by
  let S := ((LinearMap.snd k (Vec k m) (Vec k 2)).comp R).ker
  let L := (LinearMap.fst k (Vec k m) (Vec k 2)).comp R
  let Q := P.matrix (R z).2
  have sym : Q.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have diagonal (v) (hv : v∈S) : v ⬝ᵥ (hessian F z) *ᵥ v=2*((L.toMatrix' *ᵥ v) ⬝ᵥ Q *ᵥ (L.toMatrix' *ᵥ v)) := by
    rw [L.toMatrix'_mulVec,←cubicHessianMap_apply hom]
    change quad (quadricHessian k n (polar F z)) v=2*quad Q (R v).1
    rw [(quadricHessian_spec (cubicPolar_homogeneous hom z)).2.2,P.model_tangentPolar hom R model hv z]
  exact (by simpa only [L,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearMap.fst_apply] using
    polarize_restricted_quadratic _ (hessian_isSymm F z) S L.toMatrix' Q sym 2 diagonal x hx y hy)

/-- The normal part of an arbitrary displacement selects a Hessian block
of rank exactly the pencil member rank. At rank at most two a tangential
displacement belongs to the radical of a nonzero pencil direction. -/
theorem displacementHessianBlocks (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (onto : Function.Surjective R)
    (model : ∀ z,eval z F=quad (P.matrix (R z).2) (R z).1+dot (fun i ↦ eval (R z).2 (P.b i)) (R z).1+eval (R z).2 P.C)
    (minimum : P.minRank 3) (h : Vec k n) :
    (P.matrix (R h).2).rank≤(hessian F h).rank ∧
    ((hessian F h).rank≤2 → (R h).2=0 ∧ ∃ q : Vec k 2,q≠0 ∧ P.matrix q *ᵥ (R h).1=0) ∧
    ((hessian F h).rank≤1 → P.regular → R h=0) := by
  obtain ⟨J,right⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (z) : R (J z)=z := DFunLike.congr_fun right z
  let A : Matrix (Fin (m+2)) (Fin n) k := Fin.append
    (fun i : Fin m ↦ J (Pi.single i 1,0)) (fun j : Fin 2 ↦ J (0,Pi.single j 1))
  let H := hessian F h
  let W := A*H*Aᵀ
  let x : Fin m → Fin (m+2) := Fin.castAdd 2
  let t : Fin 2 → Fin (m+2) := Fin.natAdd m
  have first (i) : A (x i)=J (Pi.single i 1,0) := Fin.append_left ..
  have last (j) : A (t j)=J (0,Pi.single j 1) := Fin.append_right ..
  have entry (i j) : W i j=A i ⬝ᵥ H *ᵥ A j := by rw [dotProduct_mulVec]; rfl
  have cap : W.rank≤H.rank := (rank_mul_le_left (A*H) Aᵀ).trans (rank_mul_le_right A H)
  have block : W.submatrix x x=(2:k) • P.matrix (R h).2 := by
    ext i j
    change W (x i) (x j)=2*(P.matrix (R h).2) i j
    rw [entry,first,first,pairing P hom R model h _ _ (congrArg Prod.snd (split _)) (congrArg Prod.snd (split _)),split,split,
      single_one_dotProduct,mulVec_single_one]
    rfl
  have high := W.rank_submatrix_le x x
  rw [block,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (2:k)))] at high
  refine ⟨high.trans cap,?_⟩
  by_cases low : (hessian F h).rank≤2
  case neg => exact ⟨fun u ↦ (low u).elim,fun u ↦ (low (by omega)).elim⟩
  change H.rank≤2 at low
  have tang : (R h).2=0 := by by_contra nz; have := minimum _ nz; omega
  let B := W.submatrix x t
  have bound := MovingEightOpposite.bordered_rank W (by simp only [W,IsSymm,transpose_mul,transpose_transpose,
      show Hᵀ=H from hessian_isSymm F h,Matrix.mul_assoc]) x t (Fin.elim0 : Fin 0 → Fin (m+2))
    (fun i j ↦ by have e := congrFun (congrFun block i) j; simpa [tang,Pencil.matrix] using e)
    (fun _ j ↦ Fin.elim0 j)
  have small : B.rank≤1 := by change 2*B.rank+_≤W.rank at bound; omega
  let L := B.mulVecLin
  have dim := L.finrank_range_add_finrank_ker
  rw [show finrank k L.range=B.rank from finrank_range_mulVecLin _,finrank_fin_fun] at dim
  have cross (i j) : B i j=2*(P.matrix (Pi.single j 1) *ᵥ (R h).1) i := by
    change W (x i) (t j)=_
    rw [entry,first,last,cubicHessian_mul_swap hom,pairing P hom R model _ _ h (congrArg Prod.snd (split _)) tang,split,split,single_one_dotProduct]
  have radical (q : Vec k 2) (kill : B *ᵥ q=0) : P.matrix q *ᵥ (R h).1=0 := by
    funext i
    have z := congrFun kill i
    change (∑ j,B i j*q j)=0 at z
    rw [Fin.sum_univ_two,cross,cross] at z
    simp only [Pencil.matrix,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1:Fin 2)≠0),
      Pi.single_eq_of_ne (by decide : (0:Fin 2)≠1),one_smul,zero_smul,zero_add,add_zero] at z
    change (P.matrix q *ᵥ (R h).1) i=0
    rw [Pencil.matrix,add_mulVec,smul_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    apply (mul_eq_zero.mp _).resolve_left (NeZero.ne (2:k))
    linear_combination z
  constructor
  · intro _
    obtain ⟨q,nq⟩ := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=L.ker)).mp (by omega)
    exact ⟨tang,q.val,fun z ↦ nq (Subtype.ext z),radical q.val q.property⟩
  · intro one ⟨t,det⟩
    change H.rank≤1 at one
    have zero : B.rank=0 := by change 2*B.rank+_≤W.rank at bound; omega
    have bot : L.range=⊥ := Submodule.finrank_eq_zero.mp ((finrank_range_mulVecLin B).trans zero)
    have killed : B *ᵥ t=0 := (Submodule.mem_bot k).mp (bot ▸ LinearMap.mem_range_self L t)
    exact Prod.ext (Matrix.mulVec_injective_of_det_ne_zero det ((radical t killed).trans (Matrix.mulVec_zero _).symm)) tang

end DimensionGrowth.Pencil
