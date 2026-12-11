/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientRankFourScrollBlocks
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientSymmetricScrollRows
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientSymmetricScrollRows

/-! Row and column changes on the whole three-column scroll matrix.
The first minor and the chart ideals are retained when its rank-four
block is brought to the first scroll's block or its transpose. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
namespace ScrollMinorPresentation

variable {k : Type} [Field k] {n : ℕ} {J I : Ideal (Poly k n)} {Q : Poly k n}

def extendColumns (V : Mat k 2) : Mat k 3 := !![V 0 0,V 0 1,0; V 1 0,V 1 1,0; 0,0,1]

/-- Act on the first two columns and leave the third column as it is. -/
def changeBlockColumns (M : ScrollMinorPresentation J Q) (V : Mat k 2) (det : V.det=1) :
    ScrollMinorPresentation J Q := by
  let T := extendColumns V
  have unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
    have eq : T.det=V.det := by simp [T,extendColumns,Matrix.det_fin_three,Matrix.det_fin_two]
    rw [eq,det]; exact one_ne_zero))
  let b := M.topRow
  let d := M.bottomRow
  have hom (f : Fin 3 → Poly k n) (linear : ∀ i, (f i).IsHomogeneous 1) (j) :
      (ScrollBlocks.changedRow T f j).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin n) k 1).sum_mem fun i _ ↦ (homogeneousSubmodule _ k 1).smul_mem _ (linear i)
  refine ⟨ScrollBlocks.changedRow T b,ScrollBlocks.changedRow T d,hom b M.top_hom,hom d M.bottom_hom,
    M.firstMinor.trans ?_,fun U mask ↦ ?_⟩
  · have eq : C (V 0 0)*C (V 1 1)-C (V 0 1)*C (V 1 0)=(1:Poly k n) := by
      rw [←map_mul,←map_mul,←map_sub,←Matrix.det_fin_two,det,map_one]
    simp [ScrollBlocks.changedRow,T,extendColumns,Fin.sum_univ_three,smul_eq_C_mul]
    linear_combination -(b 0*d 1-b 1*d 0)*eq
  · rw [ScrollBlocks.changedRowMinors T unit]
    apply M.charts U
    let K := Ideal.span (Set.range b ∪ Set.range d)
    have inc (r : Fin 3 → Poly k n) (values : ∀ i,r i∈K) (j) : ScrollBlocks.changedRow T r j ∈ K :=
      K.sum_mem fun i _ ↦ by rw [smul_eq_C_mul]; exact K.mul_mem_left _ (values i)
    exact (Ideal.span_le.mpr (fun f h ↦ by
      rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact inc b (fun i ↦ Ideal.subset_span (Or.inl (Set.mem_range_self i))) i
      · exact inc d (fun i ↦ Ideal.subset_span (Or.inr (Set.mem_range_self i))) i)) mask

private theorem changeBlockColumns_entry (M : ScrollMinorPresentation J Q) (V : Mat k 2) (det : V.det=1)
    (i : Fin 2) (j : Fin 3) :
    (M.changeBlockColumns V det).entry i j=ScrollBlocks.changedRow (extendColumns V) (M.entry i) j := by
  fin_cases i <;> rfl

theorem changeBlockColumns_blockMap (M : ScrollMinorPresentation J Q) (V : Mat k 2) (det : V.det=1) (x : Vec k n) :
    (M.changeBlockColumns V det).blockMap x=M.blockMap x*V := by
  ext i j
  rw [blockMap_apply,changeBlockColumns_entry,Matrix.mul_apply]
  fin_cases j <;> simp [extendColumns,ScrollBlocks.changedRow,Fin.sum_univ_two,Fin.sum_univ_three,
    smul_eq_C_mul,blockMap_apply,mul_comm]

theorem changeBlockColumns_third (M : ScrollMinorPresentation J Q) (V : Mat k 2) (det : V.det=1) (i : Fin 2) :
    (M.changeBlockColumns V det).entry i 2=M.entry i 2 := by
  simp [changeBlockColumns_entry,ScrollBlocks.changedRow,Fin.sum_univ_three,extendColumns]

/-- Apply an SL₂ change to the whole column of every index. -/
def changeBlockRows (M : ScrollMinorPresentation J Q) (P : Mat k 2) (det : P.det=1) :
    ScrollMinorPresentation J Q :=
  M.changeRows (P 0 0) (P 0 1) (P 1 0) (P 1 1) ((Matrix.det_fin_two P).symm.trans det)

theorem changeBlockRows_entry (M : ScrollMinorPresentation J Q) (P : Mat k 2) (det : P.det=1)
    (i : Fin 2) (j : Fin 3) :
    (M.changeBlockRows P det).entry i j=C (P i 0)*M.entry 0 j+C (P i 1)*M.entry 1 j := by
  fin_cases i <;> rfl

theorem changeBlockRows_blockMap (M : ScrollMinorPresentation J Q) (P : Mat k 2) (det : P.det=1) (x : Vec k n) :
    (M.changeBlockRows P det).blockMap x=P*M.blockMap x := by
  ext i j
  simp only [blockMap_apply,changeBlockRows_entry,Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul,eval_C]

end ScrollMinorPresentation

namespace SplitQuadric
variable {k : Type} [Field k] [IsAlgClosed k]

/-- Normalize an action whose two determinantal factors cancel. -/
theorem specialLinearPair (U V : Mat k 2) (product : U.det*V.det=1) :
    ∃ P S : Mat k 2,P.det=1 ∧ S.det=1 ∧ ∀ X : Mat k 2,U*X*V=P*X*S := by
  have nonzero : V.det≠0 := right_ne_zero_of_mul (product.trans_ne one_ne_zero)
  obtain ⟨r,root⟩ := IsAlgClosed.exists_pow_nat_eq V.det (by decide : 0<2)
  have nz : r≠0 := fun eq ↦ nonzero (by simpa [eq] using root.symm)
  refine ⟨r • U,r⁻¹ • V,?_,?_,fun X ↦ ?_⟩
  · rw [det_smul,Fintype.card_fin,root,mul_comm,product]
  · rw [det_smul,Fintype.card_fin,←root,←mul_pow,inv_mul_cancel₀ nz,one_pow]
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,inv_mul_cancel₀ nz,one_smul]

/-- On the algebraic closure a common scalar makes both basis
changes special linear. The product action on matrices is preserved. -/
theorem equalSpecialDeterminantFrames {W : Type*} [AddCommGroup W] [Module k W]
    (L R : W →ₗ[k] Mat k 2) (left : Function.Surjective L) (right : Function.Surjective R)
    (values : ∀ x,(L x).det=(R x).det) : ∃ (swap : Bool) (P V : Mat k 2), P.det=1 ∧ V.det=1 ∧
      ∀ x,R x=P*(if swap then (L x)ᵀ else L x)*V := by
  obtain ⟨s,U,V,_,_,mat⟩ := equalDeterminantFrames L R left right values
  obtain ⟨x,hx⟩ := left 1
  have product : U.det*V.det=1 := by
    have pair := values x
    rw [mat,hx,transpose_one,ite_self,mul_one,det_mul,det_one] at pair
    exact pair.symm
  obtain ⟨P,S,hp,hs,action⟩ := specialLinearPair U V product
  exact ⟨s,P,S,hp,hs,fun x ↦ (mat x).trans (action _)⟩

end SplitQuadric
namespace ScrollMinorPresentation

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {J I : Ideal (Poly k n)} {Q : Poly k n}

omit [IsAlgClosed k] in
private theorem reframe (N : ScrollMinorPresentation I Q) (P V : Mat k 2) (hp : P.det=1) (hv : V.det=1)
    (L : Vec k n → Mat k 2) (block : ∀ x,P*N.blockMap x*V=L x) :
    let N' := (N.changeBlockRows P hp).changeBlockColumns V hv
    (∀ x,N'.blockMap x=L x) ∧ ∀ i,N'.entry i 2=C (P i 0)*N.entry 0 2+C (P i 1)*N.entry 1 2 :=
  ⟨fun x ↦ by rw [changeBlockColumns_blockMap,changeBlockRows_blockMap,block],fun i ↦
    (changeBlockColumns_third ..).trans (changeBlockRows_entry ..)⟩

/-- Recover the reference block whenever the given two presentations
are equivalent without transposition. No rank assumption is necessary. -/
theorem reframe_of_blockEq (M : ScrollMinorPresentation J Q) (N : ScrollMinorPresentation I Q)
    (U V : Mat k 2) (product : U.det*V.det=1) (equal : ∀ x,N.blockMap x=U*M.blockMap x*V) :
    ∃ (P S : Mat k 2) (hp : P.det=1) (hs : S.det=1),
      let N' := (N.changeBlockRows P hp).changeBlockColumns S hs
      (∀ x,N'.blockMap x=M.blockMap x) ∧ ∀ i,N'.entry i 2=C (P i 0)*N.entry 0 2+C (P i 1)*N.entry 1 2 := by
  obtain ⟨P,S,pdet,sdet,action⟩ := SplitQuadric.specialLinearPair U V product
  have inv {A : Mat k 2} (d : A.det=1) : A⁻¹.det=1 := by rw [det_nonsing_inv,d]; simp
  have unit {A : Mat k 2} (d : A.det=1) : IsUnit A.det := d ▸ isUnit_one
  refine ⟨P⁻¹,S⁻¹,inv pdet,inv sdet,reframe N _ _ _ _ M.blockMap (fun x ↦ ?_)⟩
  rw [equal,action,←Matrix.mul_assoc P⁻¹,←Matrix.mul_assoc P⁻¹,nonsing_inv_mul P (unit pdet),one_mul,
    Matrix.mul_assoc,mul_nonsing_inv S (unit sdet),mul_one]

/-- In the actual three-column presentation of the second scroll,
reframe the first two columns to the reference block or its transpose.
The same row transformation gives the new third column. All three
minors still cut out the original component on every entry chart. -/
theorem rankFour_reframe [CharZero k] (M : ScrollMinorPresentation J Q) (N : ScrollMinorPresentation I Q)
    (rank : effective Q=4) : ∃ (swap : Bool) (P V : Mat k 2) (pdet : P.det=1) (vdet : V.det=1),
      let N' := (N.changeBlockRows P pdet).changeBlockColumns V vdet
      (∀ x,N'.blockMap x=if swap then (M.blockMap x)ᵀ else M.blockMap x) ∧
      ∀ i,N'.entry i 2=C (P i 0)*N.entry 0 2+C (P i 1)*N.entry 1 2 := by
  obtain ⟨s,U,V,hu,hv,rep⟩ := SplitQuadric.equalSpecialDeterminantFrames N.blockMap M.blockMap
    (N.blockMap_surjective rank) (M.blockMap_surjective rank) (fun x ↦ (N.blockMap_det x).trans (M.blockMap_det x).symm)
  cases s with
  | false => exact ⟨false,U,V,hu,hv,reframe N U V hu hv _ (fun x ↦ (rep x).symm)⟩
  | true =>
    have vt := (det_transpose V).trans hv
    have ut := (det_transpose U).trans hu
    refine ⟨true,Vᵀ,Uᵀ,vt,ut,reframe N Vᵀ Uᵀ vt ut _ (fun x ↦ ?_)⟩
    rw [rep]
    simp [Matrix.mul_assoc]

end ScrollMinorPresentation
end DimensionGrowth
