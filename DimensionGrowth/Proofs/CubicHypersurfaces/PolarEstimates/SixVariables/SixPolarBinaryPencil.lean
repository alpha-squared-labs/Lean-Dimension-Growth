/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryGauss
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentPolars
import Mathlib.Algebra.MvPolynomial.Funext

/-! Binary quadrics through two independent geometric directions are
proportional over the original field. A nonzero member has an invertible
original symmetric matrix, including when the directions are conjugate. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {s : ℕ}

private theorem homogeneousBinary_eval (Q : Fin s → Poly k 2) (hom : ∀ i,(Q i).IsHomogeneous 2)
    (i : Fin s) (w : Vec k 2) : eval w (Q i)=binaryMomentRows Q i 0*(w 0)^2+
      binaryMomentRows Q i 1*(w 0*w 1)+binaryMomentRows Q i 2*(w 1)^2 := by
  rw [binaryMomentRows_eval Q hom]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,binaryMomentValue,add_assoc]

private theorem homogeneousBinary_matrix (Q : Fin s → Poly k 2) (hom : ∀ i,(Q i).IsHomogeneous 2)
    (two : (2:k)≠0) (i : Fin s) :
    ∃ A : Mat k 2,A.IsSymm ∧ ∀ (K : Type) [Field K] (φ : k →+* K) (y : Vec K 2),
      eval y (MvPolynomial.map φ (Q i))=quad (A.map φ) y := by
  let m := binaryMomentRows Q i
  let A : Mat k 2 := !![m 0,m 1/2;m 1/2,m 2]
  refine ⟨A,by ext a b;fin_cases a <;> fin_cases b <;> rfl,?_⟩
  intro K _ φ y
  let P (j) := MvPolynomial.map φ (Q j)
  have hm (j) : binaryMomentRows P i j=φ (m j) := coeff_map ..
  rw [show MvPolynomial.map φ (Q i)=P i from rfl,homogeneousBinary_eval P (fun j ↦ (hom j).map _) i y]
  simp only [hm]
  have nz : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr two
  simp [A,quad,dot,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply,map_ofNat]
  field_simp [nz];ring

/-- The independent geometric axes are only used after scalar extension.
The chosen quadratic matrix and all coefficients of its pencil belong
to the original field. A nonzero pencil gives a nonzero covector. -/
theorem sixPolarBinary_commonAxisPencil (Q : Fin s → Poly k 2) (hom : ∀ i,(Q i).IsHomogeneous 2)
    (T : Vec (Alg k) 2 ≃ₗ[Alg k] Vec (Alg k) 2)
    (axes : ∀ i j,eval (T (Pi.single j 1)) (geometric (Q i))=0)
    (active : ∃ i,Q i≠0) (two : (2:k)≠0) :
    ∃ (A : Mat k 2) (c : Vec k s),A.IsSymm ∧ IsUnit A ∧ c≠0 ∧
      ∀ (i : Fin s) (y : Vec k 2),eval y (Q i)=c i*quad A y := by
  classical
  let K := Alg k
  let φ := algebraMap k K
  let R (i) := linearPullback T.toLinearMap (geometric (Q i))
  have rh (i) : (R i).IsHomogeneous 2 := homogeneous_linearPullback _ ((hom i).map _)
  let a (i) := binaryMomentRows R i 1
  have mix (i) (x : Vec K 2) : eval (T x) (geometric (Q i))=a i*(x 0*x 1) := by
    have val (v) : eval (T v) (geometric (Q i))=binaryMomentRows R i 0*(v 0)^2+
      a i*(v 0*v 1)+binaryMomentRows R i 2*(v 1)^2 :=
      (eval_linearPullback T.toLinearMap v _).symm.trans (homogeneousBinary_eval R rh i v)
    have first : binaryMomentRows R i 0=0 := by
      have e := (val (Pi.single 0 1)).symm.trans (axes i 0)
      simpa [Pi.single_apply] using e
    have last : binaryMomentRows R i 2=0 := by
      have e := (val (Pi.single 1 1)).symm.trans (axes i 1)
      simpa [Pi.single_apply] using e
    simp only [val,first,last,zero_mul,zero_add,add_zero]
  obtain ⟨j,nz⟩ := active
  have gne : geometric (Q j)≠0 := fun z ↦ nz ((MvPolynomial.map_injective φ φ.injective) (z.trans (map_zero _).symm))
  have aj : a j≠0 := by
    intro van
    apply gne
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := T.surjective y
    simp [mix,van]
  have rel (i) : geometric (Q i)=C (a i/a j)*geometric (Q j) := by
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := T.surjective y
    rw [map_mul,eval_C,mix,mix];field_simp
  obtain ⟨m,hm⟩ : ∃ m,(Q j).coeff m≠0 := by
    by_contra! no
    apply nz
    ext m
    simpa using no m
  let c (i) := (Q i).coeff m/(Q j).coeff m
  have coef (i) : a i/a j=φ (c i) := by
    have e := congrArg (fun f : Poly K 2 ↦ f.coeff m) (rel i)
    simp only [geometric,coeff_map,coeff_C_mul] at e
    rw [show φ (c i)=φ ((Q i).coeff m)/φ ((Q j).coeff m) from map_div₀ ..]
    exact (eq_div_iff ((map_ne_zero φ).mpr hm)).mpr e.symm
  have prop (i) : Q i=C (c i)*Q j := by
    apply MvPolynomial.map_injective φ φ.injective
    rw [map_mul,MvPolynomial.map_C]
    exact (rel i).trans (by rw [coef];rfl)
  obtain ⟨A,symm,rep⟩ := homogeneousBinary_matrix Q hom two j
  have unit : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective A.mulVecLin)
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    let w := extendVec φ v
    let t := T.symm w
    have rad : (A.map φ) *ᵥ w=0 := by
      funext i
      have vi := congrFun hv i
      change ∑ j,A i j*v j=0 at vi
      simpa [w,extendVec,Matrix.mulVec,dotProduct] using congrArg φ vi
    have invariant (x : Vec K 2) : eval (T (x+t)) (geometric (Q j))=eval (T x) (geometric (Q j)) := by
      rw [map_add,show T t=w from T.apply_symm_apply _,show geometric (Q j)=MvPolynomial.map φ (Q j) from rfl,rep,rep]
      change (T x+w) ⬝ᵥ ((A.map φ) *ᵥ (T x+w))=T x ⬝ᵥ ((A.map φ) *ᵥ T x)
      rw [Matrix.mulVec_add,rad,add_zero,add_dotProduct,(symm.map φ).dotProduct_mulVec_comm (x:=w),rad,dotProduct_zero,add_zero]
    have prodEq (x : Vec K 2) : (x 0+t 0)*(x 1+t 1)=x 0*x 1 := by
      have eq := invariant x
      rw [mix,mix] at eq
      exact mul_left_cancel₀ aj eq
    have z := prodEq 0
    have x := prodEq ![1,0]
    have y := prodEq ![0,1]
    simp only [Pi.zero_apply,zero_add,mul_zero] at z
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,zero_add,mul_zero] at x
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,zero_add,zero_mul] at y
    have zero : t=0 := funext fun i ↦ by
      fin_cases i
      · change t 0=0;linear_combination y-z
      · change t 1=0;linear_combination x-z
    have wz : w=0 := T.symm.injective (zero.trans T.symm.map_zero.symm)
    exact funext fun i ↦ (map_eq_zero φ).mp (congrFun wz i)
  refine ⟨A,c,symm,unit,fun zero ↦ ?_,fun i y ↦ ?_⟩
  · have one : c j=1 := div_self hm
    exact one_ne_zero (one.symm.trans (congrFun zero j))
  · have id := rep k (RingHom.id k) y
    simp only [MvPolynomial.map_id] at id
    change eval y (Q j)=quad A y at id
    rw [prop,map_mul,eval_C,id]

end DimensionGrowth
