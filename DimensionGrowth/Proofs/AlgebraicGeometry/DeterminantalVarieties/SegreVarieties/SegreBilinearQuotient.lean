/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext

/-! A quotient of a quadric by a linear form on the affine Segre cone
descends from the parameter ring to a matrix linear form. This uses
the two scalar actions on the actual pair of Segre parameters. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The six coordinates of the original frame expressed in the two
row parameters and three column parameters of the Segre threefold. -/
def segreThreefold_forms (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) (h : Fin 6) : Poly k 5 :=
  ∑ i : Fin 2, ∑ j : Fin 3, C (E.symm (Matrix.single i j 1) h) * (X (i.castAdd 3)*X (j.natAdd 2))

theorem segreThreefold_forms_quadratic (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) (h) :
    (segreThreefold_forms E h).IsHomogeneous 2 := by
  exact (homogeneousSubmodule (Fin 5) k 2).sum_mem fun i _ ↦
    (homogeneousSubmodule (Fin 5) k 2).sum_mem fun j _ ↦
      ((isHomogeneous_X k (i.castAdd 3)).mul (isHomogeneous_X k (j.natAdd 2))).C_mul _

theorem segreThreefold_eval (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) (P : Poly k 6)
    (u : Vec k 2) (v : Vec k 3) :
    eval (Fin.append u v) (aeval (segreThreefold_forms E) P)=eval (E.symm (vecMulVec u v)) P := by
  have decomp : ∑ i : Fin 2,∑ j : Fin 3, (u i*v j) • Matrix.single i j (1:k)=vecMulVec u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single,Matrix.sum_apply,vecMulVec,smul_eq_mul,mul_ite,Fin.sum_univ_three]
  have identity := congrArg E.symm decomp
  simp only [map_sum,map_smul] at identity
  change aeval (R:=k) (Fin.append u v) (aeval (segreThreefold_forms E) P)=_
  rw [comp_aeval_apply,aeval_eq_eval]
  apply congrArg (fun x : Vec k 6 ↦ eval x P)
  funext h
  change eval (Fin.append u v) (segreThreefold_forms E h)=_
  simp only [segreThreefold_forms,map_sum,map_mul,eval_C,eval_X,Fin.append_left,Fin.append_right]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using
    congrFun identity h

omit [Field k] in
private theorem segre_param_split (x : Vec k 5) :
    Fin.append (fun i : Fin 2 ↦ x (i.castAdd 3)) (fun j : Fin 3 ↦ x (j.natAdd 2))=x := by
  funext h
  cases h using Fin.addCases (m:=2) (n:=3) <;> simp [Fin.append_left,Fin.append_right]

private def segreDoubleRow : Vec k 5 →ₗ[k] Vec k 5 :=
  LinearMap.pi (fun h ↦ Fin.addCases (m:=2) (n:=3) (motive:=fun _ ↦ Vec k 5 →ₗ[k] k)
    (fun i ↦ (2:k) • LinearMap.proj (i.castAdd 3)) (fun j ↦ LinearMap.proj (j.natAdd 2)) h)

private theorem segreDoubleRow_append (u : Vec k 2) (v : Vec k 3) :
    segreDoubleRow (Fin.append u v)=Fin.append ((2:k) • u) v := by
  funext h
  cases h using Fin.addCases (m:=2) (n:=3) with
  | left i => simp [segreDoubleRow,Fin.append_left]
  | right j => simp [segreDoubleRow,Fin.append_right]

private theorem segreThreefold_dilation [Infinite k] (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k)
    {d : ℕ} {P : Poly k 6} (hom : P.IsHomogeneous d) :
    linearPullback segreDoubleRow (aeval (segreThreefold_forms E) P)=C ((2:k)^d)*aeval (segreThreefold_forms E) P := by
  apply MvPolynomial.funext
  intro x
  obtain ⟨u,v,rfl⟩ : ∃ (u : Vec k 2) (v : Vec k 3),x=Fin.append u v := ⟨_,_,(segre_param_split x).symm⟩
  have tw : vecMulVec ((2:k) • u) v=2 • vecMulVec u v := by ext i j; simp [vecMulVec,two_smul]; ring
  rw [eval_linearPullback,segreDoubleRow_append,segreThreefold_eval,tw,map_nsmul,map_mul,eval_C,segreThreefold_eval]
  simpa only [←Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat,smul_eq_mul] using hom.eval_smul (2:k) (E.symm (vecMulVec u v))

/-- A quadratic in the five parameters that has weight one under
doubling the row parameter is a linear form in the six matrix entries. -/
private theorem segreThreefold_weightOne [CharZero k] (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k)
    {H : Poly k 5} (quad : H.IsHomogeneous 2) (weight : linearPullback segreDoubleRow H=C 2*H) :
    ∃ a : Poly k 6,a.IsHomogeneous 1 ∧ aeval (segreThreefold_forms E) a=H := by
  obtain ⟨T⟩ := quadraticPolar_exists quad
  have eq (u : Vec k 2) (v : Vec k 3) :
      eval (Fin.append ((2:k) • u) v) H=2*eval (Fin.append u v) H := by
    rw [←segreDoubleRow_append]
    simpa only [eval_linearPullback,map_mul,eval_C] using congrArg (eval (Fin.append u v)) weight
  let e (i : Fin 2) : Vec k 5 := Pi.single (i.castAdd 3) 1
  let f (j : Fin 3) : Vec k 5 := Pi.single (j.natAdd 2) 1
  have U (u : Vec k 2) : ∑ i,u i • e i=Fin.append u (0 : Vec k 3) := by
    funext a
    cases a using Fin.addCases (m:=2) (n:=3) with
    | left j => rw [Fin.append_left]; fin_cases j <;> norm_num [e,Fin.append_left,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,Fin.sum_univ_three]
    | right j => rw [Fin.append_right]; fin_cases j <;> norm_num [e,Fin.append_right,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,Fin.sum_univ_three]
  have V (v : Vec k 3) : ∑ j,v j • f j=Fin.append (0 : Vec k 2) v := by
    funext a
    cases a using Fin.addCases (m:=2) (n:=3) with
    | left j => rw [Fin.append_left]; fin_cases j <;> norm_num [f,Fin.append_left,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,Fin.sum_univ_three]
    | right j => rw [Fin.append_right]; fin_cases j <;> norm_num [f,Fin.append_right,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,Fin.sum_univ_three]
  have right (v : Vec k 3) : eval (Fin.append (0 : Vec k 2) v) H=0 := by
    have test := eq 0 v
    simp only [smul_zero] at test
    linear_combination -test
  have left (u : Vec k 2) : eval (Fin.append u (0 : Vec k 3)) H=0 := by
    have twice : Fin.append ((2:k) • u) (0 : Vec k 3)=2 • Fin.append u (0 : Vec k 3) := by
      funext i; cases i using Fin.addCases (m:=2) (n:=3) <;> simp [Fin.append_left,Fin.append_right,two_smul]
    have test := eq u 0
    rw [twice,←Nat.cast_smul_eq_nsmul k,quad.eval_smul] at test
    norm_num at test
    exact test
  let c (i j) := T.form (e i) (f j)
  let a : Poly k 6 := ∑ i,∑ j,C (c i j)*functionalPolynomial ((Matrix.entryLinearMap k k i j).comp E.toLinearMap)
  refine ⟨a,(homogeneousSubmodule (Fin 6) k 1).sum_mem (fun i _ ↦
    (homogeneousSubmodule (Fin 6) k 1).sum_mem fun j _ ↦ (functionalPolynomial_hom _).C_mul _),?_⟩
  apply MvPolynomial.funext
  intro x
  obtain ⟨u,v,rfl⟩ : ∃ (u : Vec k 2) (v : Vec k 3),x=Fin.append u v := ⟨_,_,(segre_param_split x).symm⟩
  let p := Fin.append u (0 : Vec k 3)
  let q := Fin.append (0 : Vec k 2) v
  have split : p+q=Fin.append u v := by funext i; cases i using Fin.addCases (m:=2) (n:=3) <;> simp [p,q,Fin.append_left,Fin.append_right]
  have twice := T.diagonal (p+q)
  simp only [map_add,LinearMap.add_apply] at twice
  rw [T.diagonal,T.diagonal,
    show eval p H=0 from left u,show eval q H=0 from right v,split,T.symm.eq q p] at twice
  have mixed : T.form p q=eval (Fin.append u v) H := by
    apply mul_left_cancel₀ (by norm_num : (2:k)≠0)
    linear_combination twice
  have cross : T.form p q=∑ i,∑ j,u i*v j*c i j := by
    change T.form (Fin.append u (0 : Vec k 3)) (Fin.append (0 : Vec k 2) v)=_
    rw [←U,←V,map_sum]
    simp [c,Fin.sum_univ_three,smul_eq_mul]
    ring
  rw [segreThreefold_eval,←mixed,cross]
  have entry (i : Fin 2) (j : Fin 3) : ((Matrix.entryLinearMap k k i j).comp E.toLinearMap) (E.symm (vecMulVec u v))=u i*v j := by
    change E (E.symm (vecMulVec u v)) i j=_
    rw [E.apply_symm_apply]; rfl
  simp only [a,map_sum,map_mul,eval_C,eval_functionalPolynomial,entry,mul_comm]

/-- If the Segre restriction of a linear form divides the restriction
of a quadratic in the parameter ring, the quotient is the restriction
of an actual linear polynomial in the original matrix coordinates. -/
theorem segreThreefold_linearQuotient [CharZero k] (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k)
    {L Q : Poly k 6} (lin : L.IsHomogeneous 1) (quad : Q.IsHomogeneous 2)
    (nz : aeval (segreThreefold_forms E) L≠0)
    (div : aeval (segreThreefold_forms E) L∣aeval (segreThreefold_forms E) Q) :
    ∃ a : Poly k 6,a.IsHomogeneous 1 ∧ aeval (segreThreefold_forms E) Q=aeval (segreThreefold_forms E) (L*a) := by
  let φ := aeval (R:=k) (segreThreefold_forms E)
  let ρ := linearPullback (segreDoubleRow (k:=k))
  obtain ⟨h,raw⟩ := div
  let H := homogeneousComponent 2 h
  have hL : (φ L).IsHomogeneous 2 := lin.aeval _ (segreThreefold_forms_quadratic E)
  have hQ : (φ Q).IsHomogeneous 4 := quad.aeval _ (segreThreefold_forms_quadratic E)
  have prod : φ Q=φ L*H := by
    have parts := congrArg (homogeneousComponent 4) (raw.trans (mul_comm _ _))
    rw [homogeneousComponent_eq_self hQ,component_mul_form hL] at parts
    simpa only [ite_eq_left (by decide : 2≤4),Nat.reduceSub,H,mul_comm] using parts
  have sl : ρ (φ L)=C 2*φ L := by simpa only [pow_one] using segreThreefold_dilation E lin
  have sq : ρ (φ Q)=C ((2:k)^2)*φ Q := segreThreefold_dilation E quad
  have zero := congrArg ρ prod
  rw [sq,map_mul,sl,prod,map_pow] at zero
  have scale : ρ H=C 2*H := by
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr (by norm_num : (2:k)≠0)) nz)
    linear_combination -zero
  obtain ⟨a,ha,eq⟩ := segreThreefold_weightOne E (homogeneousComponent_mem 2 h) scale
  change φ a=H at eq
  exact ⟨a,ha,prod.trans (by change φ L*H=φ (L*a); rw [map_mul,eq])⟩

end DimensionGrowth
