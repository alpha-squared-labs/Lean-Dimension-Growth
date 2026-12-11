/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldRadicalRank
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SymmetricPrincipalMinor
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A positive transverse quadric block forces a Hessian of strictly
larger rank on the integral cubic itself. If the rank never increased,
the Schur complement of the transverse block would give a quadratic
identity. On the span of the block this identity contradicts the
nondegeneracy of its symmetric matrix. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n R : ℕ}

private theorem flag_nondegenerate_frame (Q : Mat k n) (sym : Q.IsSymm) (S : Submodule k (Vec k n))
    (rank : finrank k (restrictedMatrixRadical Q S)+R=finrank k S) :
    ∃ W : Matrix (Fin n) (Fin R) k, (∀ i,W.col i∈S) ∧ IsUnit (Wᵀ*Q*W) := by
  let b := finBasis k S
  let B : Matrix (Fin n) (Fin (finrank k S)) k := Matrix.of fun i j ↦ (b j).val i
  have cols : B.col=S.subtype ∘ b := rfl
  have inj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_iff.mpr
    (cols ▸ b.linearIndependent.map' S.subtype S.ker_subtype)
  have range : B.mulVecLin.range=S := by
    rw [B.range_mulVecLin,cols,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,S.range_subtype]
  let D := Bᵀ*Q*B
  have ds : D.IsSymm := by change (Bᵀ*Q*B)ᵀ=Bᵀ*Q*B; simp [Matrix.transpose_mul,sym.eq,Matrix.mul_assoc]
  have r := flagFrame_gramRank B Q inj
  rw [range] at r
  have size : D.rank=R := Nat.add_left_cancel (r.trans rank.symm)
  obtain ⟨q,unit⟩ := symmetric_principalMinor D ds R size
  let W := B.submatrix id q
  have gram : Wᵀ*Q*W=D.submatrix q q := by ext i j; rfl
  exact ⟨W,fun i ↦ (b (q i)).property,gram ▸ unit⟩

private theorem nondegenerate_has_anisotropic [CharZero k] (D : Mat k R) (sym : D.IsSymm)
    (unit : IsUnit D) (positive : 0<R) : ∃ u : Vec k R,u ⬝ᵥ D *ᵥ u≠0 := by
  by_contra! zero
  have pair (x y : Vec k R) : x ⬝ᵥ D *ᵥ y=0 := by
    have sum := zero (x+y)
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,zero x,zero y,
      sym.dotProduct_mulVec_comm (x:=y) (y:=x)] at sum
    linear_combination sum/2
  let i : Fin R := ⟨0,positive⟩
  let u : Vec k R := Pi.single i 1
  have killed : D *ᵥ u=0 := by ext j; exact (single_one_dotProduct _ _).symm.trans (pair (Pi.single j 1) u)
  have dead : u=0 := Matrix.mulVec_injective_iff_isUnit.mpr unit (killed.trans (mulVec_zero _).symm)
  exact (one_ne_zero : (1:k)≠0) (by simpa [u] using congrFun dead i)

private theorem quadratic_difference_polynomial (l d : Module.Dual k (Vec k n))
    (B C : Vec k n →ₗ[k] Vec k R) : ∃ P : Poly k n, P.IsHomogeneous 2 ∧
      ∀ x,eval x P=l x*d x-(B x) ⬝ᵥ C x := by
  let t (A : Vec k n →ₗ[k] Vec k R) (i : Fin R) := (LinearMap.proj i).comp A
  let P := functionalPolynomial l*functionalPolynomial d-
    ∑ i,functionalPolynomial (t B i)*functionalPolynomial (t C i)
  refine ⟨P,((functionalPolynomial_hom l).mul (functionalPolynomial_hom d)).sub
    (IsHomogeneous.sum _ _ 2 (fun i _ ↦ (functionalPolynomial_hom _).mul (functionalPolynomial_hom _))),?_⟩
  intro x
  simp only [P,map_sub,map_mul,map_sum,eval_functionalPolynomial]
  rfl

/-- An irreducible cubic with a quadric flag of positive transverse
rank R has a point on the cubic, outside the flag hyperplane, with
Hessian rank at least R+1. -/
theorem normalFlag_onCubic_hessianRankGain [IsAlgClosed k] [CharZero k]
    {F : Poly k n} (hom : F.IsHomogeneous 3) (irr : Irreducible F) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (positive : 0<R) :
    ∃ x,eval x F=0 ∧ x∉H ∧ R+1≤(hessian F x).rank := by
  classical
  obtain ⟨_,sh,hyp,y,Q,ny,sym,hyper,grad,rad,rank⟩ := flag
  have proper : H≠⊤ := by rintro rfl; rw [finrank_top,finrank_fin_fun] at hyp; omega
  have eqA : A=restrictedMatrixRadical Q S := SetLike.coe_injective
    (rad.trans (Set.ext fun x ↦ (mem_restrictedMatrixRadical Q S x).symm))
  obtain ⟨W,inside,unit⟩ := flag_nondegenerate_frame Q sym S (eqA ▸ rank)
  let D := Wᵀ*Q*W
  have sd : D.IsSymm := by change (Wᵀ*Q*W)ᵀ=Wᵀ*Q*W; simp [Matrix.transpose_mul,sym.eq,Matrix.mul_assoc]
  have inverse (z : Vec k R) : D⁻¹ *ᵥ (D *ᵥ z)=z := by
    rw [mulVec_mulVec,D.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp unit),one_mulVec]
  let l := (2:k) • dotProductEquiv k (Fin n) y
  have lval (x : Vec k n) : l x=2*(y ⬝ᵥ x) := rfl
  have isZero (x : Vec k n) : l x=0 ↔ x∈H := by
    rw [lval,mul_eq_zero,or_iff_right (by norm_num : (2:k)≠0)]
    exact ((Set.ext_iff.mp hyper x)).symm
  have gram (x : Vec k n) : Wᵀ*hessian F x*W=l x • D := by
    have entry (M : Mat k n) (i j : Fin R) : (Wᵀ*M*W) i j=W.col i ⬝ᵥ M *ᵥ W.col j := by
      rw [dotProduct_mulVec]; rfl
    ext i j
    rw [entry,Matrix.smul_apply,smul_eq_mul,lval,show D=Wᵀ*Q*W from rfl,entry,cubicHessian_triple_swap hom,
      normalGradient_hessianPair hom sym grad (inside i) (inside j),dotProduct_smul,smul_eq_mul,dotProduct_comm x y]
    ring
  obtain ⟨p,off⟩ := SetLike.exists_notMem_of_ne_top H proper
  have lp : l p≠0 := fun eq ↦ off ((isZero p).mp eq)
  let M := hessian F p
  let B := (Wᵀ*M).mulVecLin
  let C := D⁻¹.mulVecLin.comp B
  let d := (dotProductEquiv k (Fin n) p).comp M.mulVecLin
  obtain ⟨P,hP,value⟩ := quadratic_difference_polynomial l d B C
  by_contra! no
  have zero := lowerDegree_eq_zero_on_cubicOpen hom irr H proper P (hP.totalDegree_le.trans_lt (by decide)) (by
    intro x on outside
    let N := hessian F x
    have nx : l x≠0 := fun h ↦ outside ((isZero x).mp h)
    have normal : M *ᵥ x=N *ᵥ p := cubicHessian_mul_swap hom p x
    have gramX : Wᵀ*(N*W)=l x • D := (Matrix.mul_assoc ..).symm.trans (gram x)
    have inj : Function.Injective (N*W).mulVecLin := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro u hu
      have zero : (l x) • (D *ᵥ u)=0 := by
        rw [←Matrix.smul_mulVec,←gramX,←mulVec_mulVec,show (N*W) *ᵥ u=0 from hu,mulVec_zero]
      have ku := (smul_eq_zero.mp zero).resolve_left nx
      exact (inverse u).symm.trans (by rw [ku,mulVec_zero])
    have rankW : finrank k (N*W).mulVecLin.range=R := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
    have incl : (N*W).mulVecLin.range≤N.mulVecLin.range := by
      rintro z ⟨u,hu⟩
      change (N*W) *ᵥ u=z at hu
      exact ⟨W *ᵥ u,(mulVec_mulVec u N W).trans hu⟩
    have onto : (N*W).mulVecLin.range=N.mulVecLin.range := Submodule.eq_of_le_of_finrank_le incl (by
      rw [rankW,Matrix.finrank_range_mulVecLin]; exact Nat.lt_succ_iff.mp (no x on outside))
    obtain ⟨u,ev⟩ := (show N *ᵥ p∈(N*W).mulVecLin.range from onto.symm ▸ LinearMap.mem_range_self N.mulVecLin p)
    change (N*W) *ᵥ u=N *ᵥ p at ev
    have bx : B x=Wᵀ *ᵥ (N *ᵥ p) := by change (Wᵀ*M) *ᵥ x=_; rw [←mulVec_mulVec,normal]
    have scale : B x=l x • (D *ᵥ u) := by
      rw [bx,←ev,mulVec_mulVec,gramX,Matrix.smul_mulVec]
    have cu : C x=l x • u := by change D⁻¹ *ᵥ B x=_; rw [scale,mulVec_smul,inverse]
    have product : B x ⬝ᵥ u=d x := by
      rw [bx,dotProduct_comm,Matrix.dotProduct_transpose_mulVec,dotProduct_comm (N *ᵥ p),
        (hessian_isSymm F x).dotProduct_mulVec_comm, mulVec_mulVec,ev]
      change p ⬝ᵥ N *ᵥ p=p ⬝ᵥ M *ᵥ x
      rw [normal]
    rw [value,cu,dotProduct_smul,smul_eq_mul,product,sub_self])
  obtain ⟨u,anis⟩ := nondegenerate_has_anisotropic D sd unit positive
  let x := W *ᵥ u
  have xs : x∈S := by
    apply (show W.mulVecLin.range≤S from by rw [W.range_mulVecLin]; exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inside i))
    exact ⟨u,rfl⟩
  have bx : B x=l p • (D *ᵥ u) := by
    change (Wᵀ*M) *ᵥ (W *ᵥ u)=_
    rw [mulVec_mulVec,show Wᵀ*M*W=l p • D from gram p,Matrix.smul_mulVec]
  have cu : C x=l p • u := by change D⁻¹ *ᵥ B x=_; rw [bx,mulVec_smul,inverse]
  have test := value x
  rw [zero,map_zero,(isZero x).mpr (sh xs),zero_mul,bx,cu,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm (D *ᵥ u)] at test
  exact (mul_ne_zero lp (mul_ne_zero lp anis)) (sub_eq_zero.mp (by simpa [eq_comm] using test)).symm

end DimensionGrowth
