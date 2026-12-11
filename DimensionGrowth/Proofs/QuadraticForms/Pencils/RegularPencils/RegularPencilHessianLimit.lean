/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHessianPencil
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.MvPolynomial.Funext

/-! A bordered nonsingular limit detects a full minor in a linear family
of Hessians. The two normal directions are rescaled by the parameter. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {m n : ℕ}

private theorem isotropic_bordered_det (A : Mat k m) (sym : A.IsSymm) (unit : A.det≠0)
    (B : Matrix (Fin m) (Fin 2) k) (x : Vec k m) (first : B.col 0=A *ᵥ x)
    (iso : x ⬝ᵥ B.col 0=0) (cross : x ⬝ᵥ B.col 1≠0) :
    (fromBlocks A B Bᵀ (0 : Mat k 2)).det≠0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (fromBlocks A B Bᵀ (0 : Mat k 2)).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v van
  change (fromBlocks A B Bᵀ (0 : Mat k 2)) *ᵥ v=0 at van
  rw [fromBlocks_mulVec,zero_mulVec,add_zero] at van
  let z := v ∘ Sum.inl
  let a := v (Sum.inr 0)
  let b := v (Sum.inr 1)
  have top : A *ᵥ z + a • B.col 0 + b • B.col 1=0 := by
    funext i
    have row := congrFun van (Sum.inl i)
    simpa [z,a,b,mulVec,dotProduct,Fin.sum_univ_two,col,add_assoc,mul_comm] using row
  have bot (j : Fin 2) : B.col j ⬝ᵥ z=0 := congrFun van (Sum.inr j)
  have zero : x ⬝ᵥ A *ᵥ z=0 := by rw [sym.dotProduct_mulVec_comm,←first,dotProduct_comm,bot]
  have val := congrArg (fun w : Vec k m ↦ x ⬝ᵥ w) top
  simp only [dotProduct_add,dotProduct_smul,zero,iso,mul_zero,zero_add,dotProduct_zero,smul_eq_mul] at val
  have bz := (mul_eq_zero.mp val).resolve_right cross
  rw [bz,zero_smul,add_zero,first,←mulVec_smul,←mulVec_add] at top
  have vz := Matrix.mulVec_injective_of_det_ne_zero unit (top.trans A.mulVec_zero.symm)
  have val' := congrArg (fun w : Vec k m ↦ B.col 1 ⬝ᵥ w) vz
  rw [dotProduct_add,bot,dotProduct_smul,zero_add,dotProduct_zero,smul_eq_mul,dotProduct_comm] at val'
  have az := (mul_eq_zero.mp val').resolve_right cross
  rw [az,zero_smul,add_zero] at vz
  funext i
  rcases i with i|i
  · exact congrFun vz i
  · fin_cases i
    · exact az
    · exact bz

/-- The tangent block of M vanishes and the tangent block of N is A.
A nonzero isotropic cross term in the two remaining columns gives rank
at least m+2 in some member M+tN. -/
theorem isotropic_bordered_rankGain [Infinite k] (M N : Mat k n)
    (U : Matrix (Fin m ⊕ Fin 2) (Fin n) k) (A : Mat k m) (B : Matrix (Fin m) (Fin 2) k)
    (sym : A.IsSymm) (unit : A.det≠0) (x : Vec k m) (first : B.col 0=A *ᵥ x)
    (iso : x ⬝ᵥ B.col 0=0) (cross : x ⬝ᵥ B.col 1≠0)
    (tangent : ∀ i j,(U*M*Uᵀ) (.inl i) (.inl j)=0)
    (normal : ∀ i j,(U*N*Uᵀ) (.inl i) (.inl j)=A i j)
    (upper : ∀ i j,(U*M*Uᵀ) (.inl i) (.inr j)=B i j)
    (lower : ∀ i j,(U*M*Uᵀ) (.inr j) (.inl i)=B i j) :
    ∃ t : k,t≠0 ∧ m+2≤(M+t • N).rank := by
  classical
  let I := Fin m ⊕ Fin 2
  let G := U*M*Uᵀ
  let H := U*N*Uᵀ
  let aff (i j : I) : Poly k 1 := C (G i j)+X 0*C (H i j)
  let D : Matrix I I (Poly k 1) := Matrix.of (Sum.elim
    (fun i ↦ Sum.elim (fun j ↦ C (A i j)) (fun j ↦ aff (.inl i) (.inr j)))
    (fun i ↦ Sum.elim (fun j ↦ aff (.inr i) (.inl j)) (fun j ↦ X 0*aff (.inr i) (.inr j))))
  have ev : (eval (0 : Vec k 1)).mapMatrix D=fromBlocks A B Bᵀ (0 : Mat k 2) := by
    ext (i|i) (j|j) <;> simp [D,aff,G,upper,lower]
  have nd : D.det≠0 := by
    intro eq
    have zero := congrArg (eval (0 : Vec k 1)) eq
    rw [RingHom.map_det,ev,map_zero] at zero
    exact isotropic_bordered_det A sym unit B x first iso cross zero
  obtain ⟨s,good⟩ : ∃ s : Vec k 1,eval s (X 0*D.det)≠0 := by
    by_contra! miss
    exact mul_ne_zero (X_ne_zero 0) nd (MvPolynomial.funext fun s ↦ (miss s).trans (map_zero _).symm)
  rw [map_mul,eval_X,RingHom.map_det] at good
  let c : I → k := Sum.elim (fun _ ↦ 1) (fun _ ↦ s 0)
  let W := diagonal c
  have gram : W*(U*(M+s 0 • N)*Uᵀ)*W=s 0 • (eval s).mapMatrix D := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    ext (i|i) (j|j) <;> simp [W,c,D,aff,G,H,tangent,normal] <;> ring
  have ht := left_ne_zero_of_mul good
  have invert : (W*(U*(M+s 0 • N)*Uᵀ)*W).det≠0 := by
    rw [gram,det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht) (right_ne_zero_of_mul good)
  have cap := (rank_mul_le_left (W*(U*(M+s 0 • N)*Uᵀ)) W).trans ((rank_mul_le_right W _).trans
    ((rank_mul_le_left (U*(M+s 0 • N)) Uᵀ).trans (rank_mul_le_right U _)))
  rw [rank_of_det_ne_zero invert,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at cap
  exact ⟨s 0,ht,cap⟩

end DimensionGrowth
