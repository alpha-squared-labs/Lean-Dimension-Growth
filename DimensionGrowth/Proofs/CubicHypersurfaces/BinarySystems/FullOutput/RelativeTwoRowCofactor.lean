/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputLocalHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputLift

/-! A maximal minor of the first block selects the chart in which the
two extra rows are evaluated on cofactor vectors. A second maximal
minor normalizes the remaining two rows at the same absolute value. -/
public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {r n : ℕ}

@[expose] def twoRowCofactor (A : Matrix (Fin r) (Fin n) k) (G : Matrix (Fin 2) (Fin n) k)
    (i j : Fin (r+1) → Fin n) : k :=
  let X := binaryOutputLift (rowMinor A)
  (G*ᵥX i) 0*(G*ᵥX j) 1-(G*ᵥX i) 1*(G*ᵥX j) 0

/-- The product of a minor of A and a minor after adjoining two rows
is controlled by the determinants of the two restricted rows on
cofactor vectors. At a nonarchimedean place one may take c=1. -/
theorem relativeTwoRowCofactor_local (A : Matrix (Fin r) (Fin n) k) (G : Matrix (Fin 2) (Fin n) k)
    (sur : Function.Surjective (fromRows A G).mulVec) (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1≤c)
    (cost : IsNonarchimedean v ∨ ((r+2).factorial:ℝ)≤c) (a : Fin r → Fin n) (d : Fin r ⊕ Fin 2 → Fin n) :
    v (rowMinor A a*rowMinor (fromRows A G) d)≤c*⨆ ij : (Fin (r+1) → Fin n) × (Fin (r+1) → Fin n),
      v (twoRowCofactor A G ij.1 ij.2) := by
  classical
  have sa : Function.Surjective A.mulVec := fun t ↦ (sur (Sum.elim t 0)).imp fun x h ↦
    funext fun i ↦ congrFun h (.inl i)
  have nonzero {m : ℕ} (W : Matrix (Fin m) (Fin n) k) (onto : Function.Surjective W.mulVec) : rowMinor W≠0 := by
    have ind : LinearIndependent k W.row := linearIndependent_iff_card_eq_finrank_span.mpr (by
      rw [Set.finrank,W.finrank_span_range_row,mulVec_surjective_iff_rank_eq_card.mp onto])
    obtain ⟨i,h⟩ := some_minor_ne_zero W ind
    exact fun eq ↦ h (congrFun eq i)
  have na := nonzero A sa
  let _ : Nonempty (Fin r → Fin n) := ⟨a⟩
  let _ : Nonempty (Fin n) := ⟨d (.inr 0)⟩
  obtain ⟨b,hb⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (rowMinor A i))
  let D := A.submatrix id b
  have pos : 0<v D.det := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp na
    exact (v.pos hi).trans_le ((Finite.le_ciSup (fun i ↦ v (rowMinor A i)) i).trans_eq hb.symm)
  have unit : IsUnit D.det := isUnit_iff_ne_zero.mpr fun z ↦ by simp [z] at pos
  let C := G.submatrix id b * D⁻¹
  let X := G-C*A
  have cut : X.submatrix id b=0 := by
    change G.submatrix id b-(G.submatrix id b * D⁻¹)*D=0
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul D unit,Matrix.mul_one,sub_self]
  have residual (w : Vec k n) (aw : A*ᵥw=0) : G*ᵥw=X*ᵥw := by
    rw [show X=G-C*A from rfl,sub_mulVec,←mulVec_mulVec,aw,mulVec_zero,sub_zero]
  have sx : Function.Surjective X.mulVec := by
    intro t
    obtain ⟨w,h⟩ := sur (Sum.elim (0 : Vec k r) t)
    have aw : A*ᵥw=0 := funext fun i ↦ congrFun h (.inl i)
    exact ⟨w,(residual w aw).symm.trans (funext fun i ↦ congrFun h (.inr i))⟩
  obtain ⟨P,Y,changeX,detP,small⟩ := localGrassmannFrame v X (nonzero X sx)
  have detG : rowMinor (fromRows A G) d=P.det*rowMinor (fromRows A Y) d :=
    rowMinor_restrictedRows A sa G Y P (fun w aw ↦ by rw [residual w aw,changeX,←mulVec_mulVec]) d
  let w (j : Fin n) := binaryOutputLift (rowMinor A) (Fin.cons j b)
  have read (i : Fin 2) (j : Fin n) : (G*ᵥw j) i=D.det*X i j := by
    rw [residual _ (binaryOutputLift_in_kernel ..)]
    change X.row i ⬝ᵥ binaryOutputLift (rowMinor A) (Fin.cons j b)=_
    rw [binaryOutputLift,dotProduct_sum,Fin.sum_univ_succ]
    simp only [dotProduct_smul,dotProduct_single_one,smul_eq_mul,Fin.val_zero,pow_zero,one_mul,Fin.cons_zero,Fin.cons_succ]
    have zero (l : Fin r) : X i (b l)=0 := congrFun (congrFun cut i) l
    simp [zero,D,rowMinor]
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (rowMinor X j))
  have evals : twoRowCofactor A G (Fin.cons (j 0) b) (Fin.cons (j 1) b)=D.det^2*rowMinor X j := by
    change (G*ᵥw (j 0)) 0*(G*ᵥw (j 1)) 1-(G*ᵥw (j 0)) 1*(G*ᵥw (j 1)) 0=_
    simp only [read,rowMinor,det_fin_two,submatrix_apply,id_eq]
    ring
  let M := ⨆ ij : (Fin (r+1) → Fin n) × (Fin (r+1) → Fin n),v (twoRowCofactor A G ij.1 ij.2)
  have wedge : v D.det^2*v P.det≤M := by
    rw [detP,←hj,←map_pow,←map_mul,←evals]
    exact Finite.le_ciSup (fun ij : (Fin (r+1) → Fin n) × (Fin (r+1) → Fin n) ↦
      v (twoRowCofactor A G ij.1 ij.2)) (Fin.cons (j 0) b,Fin.cons (j 1) b)
  have budget := binaryRows_localMinor v hc cost A Y na small d
  rw [←hb,one_pow,mul_one] at budget
  have prior : v (rowMinor A a)≤v D.det := (Finite.le_ciSup (fun i ↦ v (rowMinor A i)) a).trans_eq hb.symm
  rw [detG,map_mul,map_mul]
  calc
    _ ≤ v D.det*(v P.det*(c*v D.det)) :=
      mul_le_mul prior (mul_le_mul_of_nonneg_left budget (v.nonneg _)) (mul_nonneg (v.nonneg _) (v.nonneg _)) pos.le
    _ = c*(v D.det^2*v P.det) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left wedge (zero_le_one.trans hc)

end DimensionGrowth
