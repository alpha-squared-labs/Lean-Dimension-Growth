/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.QuinticSegreProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles

/-! Reflection in either endpoint of a secant between two singular
points preserves a quartic. Two such reflections induce a row shear
of a two-by-three matrix when the rank-one matrices are singular. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- On the two-parameter span of two singular points a quartic is a
scalar multiple of the product of the squares of the two parameters. -/
theorem quartic_singularSecant {F : Poly k n} (quartic : F.IsHomogeneous 4) {x y : Vec k n}
    (hx : x∈singularCone F) (hy : y∈singularCone F) :
    ∀ a b : k,eval (a • x+b • y) F=a^2*b^2*eval (x+y) F := by
  let L := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 0).smulRight x +
    (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).smulRight y
  let Q := linearPullback L F
  obtain ⟨P,_,formula,_⟩ := binaryForm_univariate Q (homogeneous_linearPullback L quartic)
  have frame (a b : k) : L ![a,b]=a • x+b • y := rfl
  have left : L ![1,0]=x := by simp [frame]
  have right : L ![0,1]=y := by simp [frame]
  have pull {v : Vec k 2} (point : L v∈singularCone F) : v∈singularCone Q := by
    refine ⟨(eval_linearPullback ..).trans point.1,fun i ↦ ?_⟩
    change gradientAt (linearPullback L F) v i=0
    simp [gradientAt_linearPullback,show gradientAt F (L v)=0 from funext point.2]
  obtain ⟨l,dl⟩ := pull (v:=![1,0]) (left.symm ▸ hx)
  obtain ⟨r,dr⟩ := pull (v:=![0,1]) (right.symm ▸ hy)
  have h3 := dl 1
  have h1 := dr 0
  have c4 : P.coeff 4=0 := by
    simpa [←formula,Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two] using l
  have c0 : P.coeff 0=0 := by
    simpa [←formula,Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two] using r
  have c3 : P.coeff 3=0 := by
    simpa [←formula,Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      pderiv_monomial,eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two] using h3
  have c1 : P.coeff 1=0 := by
    simpa [←formula,Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      pderiv_monomial,eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two] using h1
  intro a b
  have value (u v : k) : eval (u • x+v • y) F=P.coeff 2*(u^2*v^2) := by
    rw [←frame,←eval_linearPullback,←show P.homogenize 4=linearPullback L F from formula]
    simp [Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two,c0,c1,c3,c4]
  rw [value,←show (1:k) • x+(1:k) • y=x+y by simp,value]
  ring

/-- A shear of the upper row preserves any quartic singular along all
the rank-one matrices. The change is made in the stated matrix frame. -/
theorem segreQuartic_upperShear [CharZero k] {F : Poly k n} (quartic : F.IsHomogeneous 4)
    (E : Vec k n ≃ₗ[k] Matrix (Fin 2) (Fin 3) k)
    (sing : ∀ (s t : k) (u : Vec k 3),E.symm (Matrix.of ![s • u,t • u])∈singularCone F)
    (a b : Vec k 3) (t : k) : eval (E.symm (Matrix.of ![a+t • b,b])) F=eval (E.symm (Matrix.of ![a,b])) F := by
  let value (A B : Vec k 3) := eval (E.symm (Matrix.of ![A,B])) F
  have reflection (A : Vec k 3) (s u : k) :
      value (-(A+s • b)+u • b) b=value ((A+s • b)+u • b) b := by
    let X := E.symm (Matrix.of ![A+s • b,0])
    let Y := E.symm (Matrix.of ![u • b,b])
    have hx : X∈singularCone F := by simpa [X] using sing 1 0 (A+s • b)
    have hy : Y∈singularCone F := by simpa [Y] using sing u 1 b
    have reflected := quartic_singularSecant quartic hx hy (-1) 1
    have sum (v : Vec k 3) : E.symm (Matrix.of ![v,0])+Y=E.symm (Matrix.of ![v+u • b,b]) := by
      change E.symm _+E.symm _=E.symm _
      rw [←map_add]
      apply congrArg E.symm
      funext i
      fin_cases i <;> simp
    have neg : -X=E.symm (Matrix.of ![-(A+s • b),0]) := by
      change -E.symm _=E.symm _
      rw [←map_neg]
      apply congrArg E.symm
      funext i
      fin_cases i <;> simp
    rw [neg_one_smul,one_smul,neg_one_sq,one_pow,one_mul,one_mul,neg,sum,show X=E.symm (Matrix.of ![A+s • b,0]) from rfl,sum] at reflected
    exact reflected
  have first := reflection a t 0
  have second := reflection a (t/2) (-(t/2))
  have plus : a+(t/2) • b+(-(t/2)) • b=a := by simp [neg_smul]
  have minus : -(a+(t/2) • b)+(-(t/2)) • b= -(a+t • b) := by
    ext i
    simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [minus,plus] at second
  simp only [zero_smul,add_zero] at first
  exact first.symm.trans second

end DimensionGrowth
