/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicDiscriminantFrame
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagLocal
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputChart
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.MvPolynomial.Funext

/-! A nonzero minor of the smaller space selects a binary residual frame.
Its two-row minors are the corresponding minors of the larger space,
divided by the selected minor. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n r : ℕ}

theorem relativeBinary_schurMinor (A : Matrix (Fin r) (Fin n) k) (D : Matrix (Fin 2) (Fin n) k)
    (d : Fin r → Fin n) (nz : rowMinor A d ≠ 0) (j : Fin 2 → Fin n) :
    let C := D.submatrix id d * (A.submatrix id d)⁻¹
    rowMinor (fromRows A D) (Sum.elim d j)=rowMinor A d * rowMinor (D-C*A) j := by
  classical
  let P := A.submatrix id d
  let _ : Invertible P := P.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr nz)
  have block : (fromRows A D).submatrix id (Sum.elim d j)=
      fromBlocks P (A.submatrix id j) (D.submatrix id d) (D.submatrix id j) := by
    ext i l; cases i <;> cases l <;> rfl
  change _=(rowMinor A d)*_
  rw [rowMinor,block,det_fromBlocks₁₁,invOf_eq_nonsing_inv]
  rfl

private theorem normalizedBinary_tensor [CharZero k] [Nonempty (Fin n)]
    (F : Poly k n) (hom : F.IsHomogeneous 3) (Y : Matrix (Fin 2) (Fin n) k)
    (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1≤c) (cost : IsNonarchimedean v ∨ (n:ℝ)≤c)
    (bound : ∀ i j,v (Y i j)≤1) (r i j : Fin 2) :
    let T := ⨆ t : Fin n × Fin n × Fin n,v (hessian F (Pi.single t.1 1) t.2.1 t.2.2)
    v (hessian (linearPullback Yᵀ.mulVecLin F) (Pi.single r 1) i j)≤c^3*T := by
  classical
  intro T
  have sum (a t : Fin n → k) {M : ℝ} (ha : ∀ l,v (a l)≤1) (hb : ∀ l,v (t l)≤M) :
      v (∑ l,a l*t l)≤c*M :=
    binaryChart_sumBound v hc (by simpa using cost) _ (fun l ↦ by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right (ha l) (v.nonneg _)).trans (by simpa using hb l))
  let H := hessian F (Y.row r)
  have entry (a b : Fin n) : v (H a b)≤c*T := by
    let e (q : Fin n) : Vec k n := Pi.single q 1
    have eq : Y.row r=∑ q,Y r q • e q := by ext q; simp [e,Pi.single_apply]
    have expand := congrArg (cubicHessianMap F) eq
    rw [map_sum] at expand
    simp only [map_smul] at expand
    change cubicHessianMap F (Y.row r)=∑ l,(Y r l) • cubicHessianMap F (e l) at expand
    simp only [cubicHessianMap_apply hom] at expand
    have tensor := congrArg (fun M : Mat k n ↦ M a b) expand
    change hessian F (Y.row r) a b=(∑ l,(Y r l) • hessian F (e l)) a b at tensor
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at tensor
    change v (hessian F (Y.row r) a b)≤_
    rw [tensor]
    exact sum _ _ (bound r) (fun q ↦ Finite.le_ciSup (fun t : Fin n × Fin n × Fin n ↦
      v (hessian F (Pi.single t.1 1) t.2.1 t.2.2)) (q,a,b))
  have mid (l : Fin n) : v ((Y*H) i l)≤c*(c*T) := by
    rw [Matrix.mul_apply]
    exact sum _ _ (bound i) (fun a ↦ entry a l)
  rw [hessian_linearPullback _ hom,Matrix.toMatrix'_mulVecLin,transpose_transpose,
    mulVecLin_apply,mulVec_single_one]
  change v ((Y*H*Yᵀ) i j)≤_
  rw [Matrix.mul_apply]
  have rhs := sum (Y.row j) (fun l ↦ (Y*H) i l) (bound j) mid
  simpa only [row_apply,transpose_apply,mul_comm (Y j _) _,show c*(c*(c*T))=c^3*T by ring] using rhs

/-- At every place the quotient discriminant times the sixth power of
each original minor of the kernel has a uniform tensor bound. -/
theorem relativeBinary_discriminantLocal [CharZero k] [Nonempty (Fin n)]
    (F : Poly k n) (hom : F.IsHomogeneous 3) (G : Poly k 2)
    (A : Matrix (Fin r) (Fin n) k) (D L : Matrix (Fin 2) (Fin n) k)
    (null : A*Lᵀ=0) (dual : D*Lᵀ=1)
    (restrict : ∀ C : Matrix (Fin 2) (Fin r) k, linearPullback (D-C*A)ᵀ.mulVecLin F=G)
    (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1≤c)
    (cost : IsNonarchimedean v ∨ ((n:ℝ)≤c ∧ 2≤c)) (d : Fin r → Fin n) :
    let T := ⨆ t : Fin n × Fin n × Fin n,v (hessian F (Pi.single t.1 1) t.2.1 t.2.2)
    v (binaryFrameDiscriminant G * (rowMinor A d)^6)≤
      c^17*(⨆ j,v (rowMinor (fromRows A D) j))^6*T^4 := by
  classical
  intro T
  rw [map_mul,map_pow]
  have tp : 0≤T := Real.iSup_nonneg_of_nonnegHomClass v _
  have cp : 0≤c := zero_le_one.trans hc
  by_cases nz : rowMinor A d=0
  · rw [nz,map_zero,zero_pow (by decide : 6≠0),mul_zero]; positivity
  let C := D.submatrix id d * (A.submatrix id d)⁻¹
  let X := D-C*A
  have right : X*Lᵀ=1 := by simp [X,Matrix.sub_mul,Matrix.mul_assoc,null,dual]
  have ind : LinearIndependent k X.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,X.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp
      (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,right⟩)])
  obtain ⟨j,nj⟩ := some_minor_ne_zero X ind
  have nx : rowMinor X ≠ 0 := fun z ↦ nj (congrFun z j)
  obtain ⟨P,Y,factor,det,small⟩ := localGrassmannFrame v X nx
  let H := linearPullback Yᵀ.mulVecLin F
  have homogeneous : H.IsHomogeneous 3 := homogeneous_linearPullback _ hom
  have pull : linearPullback Pᵀ.mulVecLin H=G := by
    rw [←restrict C]
    apply MvPolynomial.funext
    intro z
    change eval z (linearPullback Pᵀ.mulVecLin (linearPullback Yᵀ.mulVecLin F))=eval z (linearPullback Xᵀ.mulVecLin F)
    rw [eval_linearPullback,eval_linearPullback,eval_linearPullback,factor,transpose_mul,Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec]
  have disc := binaryFrameDiscriminant_pullback homogeneous Pᵀ
  rw [pull,det_transpose] at disc
  have cap := binaryFrameDiscriminant_local v hc (cost.imp_right And.right) H
    (show 0≤c^3*T by positivity) (normalizedBinary_tensor F hom Y v hc (cost.imp_right And.left) small)
  let _ : Nonempty (Fin 2 → Fin n) := ⟨j⟩
  obtain ⟨s,hs⟩ := exists_eq_ciSup_of_finite (f:=fun s ↦ v (rowMinor X s))
  have compare : v P.det*v (rowMinor A d)≤⨆ i,v (rowMinor (fromRows A D) i) := by
    rw [det,←hs,mul_comm,←map_mul,←relativeBinary_schurMinor A D d nz s]
    exact Finite.le_ciSup (fun t ↦ v (rowMinor (fromRows A D) t)) (Sum.elim d s)
  rw [disc,map_mul,map_pow]
  calc
    _ = (v P.det*v (rowMinor A d))^6*v (binaryFrameDiscriminant H) := by ring
    _ ≤ (⨆ i,v (rowMinor (fromRows A D) i))^6*(c^5*(c^3*T)^4) :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg (v.nonneg _) (v.nonneg _)) compare 6) cap
        (v.nonneg _) (Even.pow_nonneg (by decide : Even 6) _)
    _ = _ := by ring

end DimensionGrowth
