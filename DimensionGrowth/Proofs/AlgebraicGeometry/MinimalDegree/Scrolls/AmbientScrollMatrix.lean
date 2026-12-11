/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollDivisors
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The bordered matrix obtained from the equations of the two
scrolls in the classification for a spanning singular component. Each entry is a linear functional in the
original coordinates. Divisibility by the projected quadric yields
the remaining linear entry, also when the residual cubic is zero. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- In the projected block, the column of the first scroll is
`(e,f)` and the row of the second is `(g,h)`. -/
structure ScrollMatrixBlock (k : Type) [Field k] (n : ℕ) where
  a : Dual k (Vec k n)
  b : Dual k (Vec k n)
  c : Dual k (Vec k n)
  d : Dual k (Vec k n)
  e : Dual k (Vec k n)
  f : Dual k (Vec k n)
  g : Dual k (Vec k n)
  h : Dual k (Vec k n)

namespace ScrollMatrixBlock

@[expose] def quadric (T : ScrollMatrixBlock k n) : Poly k n :=
  functionalPolynomial T.a*functionalPolynomial T.d-functionalPolynomial T.b*functionalPolynomial T.c

def adjugatePair (T : ScrollMatrixBlock k n) : Poly k n :=
  functionalPolynomial T.g*(functionalPolynomial T.d*functionalPolynomial T.e-functionalPolynomial T.b*functionalPolynomial T.f)+
  functionalPolynomial T.h*(functionalPolynomial T.a*functionalPolynomial T.f-functionalPolynomial T.c*functionalPolynomial T.e)

theorem homogeneous_quadric (T : ScrollMatrixBlock k n) : T.quadric.IsHomogeneous 2 :=
  ((functionalPolynomial_hom T.a).mul (functionalPolynomial_hom T.d)).sub
    ((functionalPolynomial_hom T.b).mul (functionalPolynomial_hom T.c))

private theorem homogeneous_adjugatePair (T : ScrollMatrixBlock k n) : T.adjugatePair.IsHomogeneous 3 :=
  ((functionalPolynomial_hom T.g).mul (((functionalPolynomial_hom T.d).mul (functionalPolynomial_hom T.e)).sub
    ((functionalPolynomial_hom T.b).mul (functionalPolynomial_hom T.f)))).add
  ((functionalPolynomial_hom T.h).mul (((functionalPolynomial_hom T.a).mul (functionalPolynomial_hom T.f)).sub
    ((functionalPolynomial_hom T.c).mul (functionalPolynomial_hom T.e))))

/-- On the rank-one quadric the adjugate pairing is exactly the
product of the two scroll equations from opposite factors. On the
conic double cover the same identity specializes at `w=u,z=v`. -/
theorem adjugatePair_on_parameter (T : ScrollMatrixBlock k n) (x : Vec k n) (u v w z : k)
    (ha : T.a x=u*w) (hb : T.b x=u*z) (hc : T.c x=v*w) (hd : T.d x=v*z) :
    eval x T.adjugatePair=(u*T.f x-v*T.e x)*(w*T.h x-z*T.g x) := by
  simp only [adjugatePair,map_mul,map_add,map_sub,eval_functionalPolynomial,ha,hb,hc,hd]
  ring

private def border (T : ScrollMatrixBlock k n) (s : k) (l : Dual k (Vec k n)) :
    Vec k n →ₗ[k] Mat k 3 where
  toFun x := !![T.a x,T.b x,T.e x; T.c x,T.d x,T.f x; -s*T.g x,-s*T.h x,l x]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' t x := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm]

/-- The top-left minor is retained so that the original projection
coordinate can later be restored in the bottom-right entry. -/
@[expose] def determinantWithMinor (Q F : Poly k n) : Prop :=
  ∃ L : Vec k n →ₗ[k] Mat k 3, (∀ x, eval x F=(L x).det) ∧
    ∀ x, eval x Q=L x 0 0*L x 1 1-L x 0 1*L x 1 0

theorem determinantWithMinor.forget {Q F : Poly k n} (h : determinantWithMinor Q F) :
    ∃ L : Vec k n →ₗ[k] Mat k 3, ∀ x, eval x F=(L x).det := by
  obtain ⟨L,h,_⟩ := h
  exact ⟨L,h⟩

/-- A product identity on the projected quadric lifts to an actual
cubic determinant. The degree-three homogeneous component of
the quotient identity supplies the bottom-right linear form. -/
theorem determinantWithMinor_of_quadricPair [IsAlgClosed k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (cubic : F.IsHomogeneous 3) (irr : Irreducible T.quadric) (s : k)
    (on : ∀ x, eval x T.quadric=0 → eval x F=s*eval x T.adjugatePair) :
    determinantWithMinor T.quadric F := by
  let H := F-C s*T.adjugatePair
  let I := Ideal.span ({T.quadric} : Set (Poly k n))
  have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have van : H∈vanishingIdeal k (zeroLocus k I) := by
    intro x hx
    change eval x (F-C s*T.adjugatePair)=0
    rw [map_sub,map_mul,eval_C,on x (hx _ (Ideal.mem_span_singleton_self _)),sub_self]
  rw [vanishingIdeal_zeroLocus_eq_radical,prime.radical] at van
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp van
  have hom : H.IsHomogeneous 3 := cubic.sub (T.homogeneous_adjugatePair.C_mul _)
  have eq := congrArg (homogeneousComponent 3) (ht.trans (mul_comm T.quadric t))
  rw [homogeneousComponent_eq_self hom,component_mul_form T.homogeneous_quadric] at eq
  have factor : H=homogeneousComponent 1 t*T.quadric := by simpa using eq
  obtain ⟨v,linear⟩ := homogeneous_one (homogeneousComponent_mem 1 t)
  let l : Dual k (Vec k n) := dotProductEquiv k (Fin n) v
  refine ⟨T.border s l,fun x ↦ ?_,fun x ↦ by simp [border,quadric,eval_functionalPolynomial]⟩
  have comp : eval x (homogeneousComponent 1 t)=l x := by
    rw [linear]
    simp [l,linForm,dotProduct]
  have identity := congrArg (eval x) factor
  change eval x (F-C s*T.adjugatePair)=_ at identity
  simp only [map_sub,map_mul,eval_C,comp,quadric,adjugatePair,map_add,eval_functionalPolynomial] at identity
  simp [border,Matrix.det_fin_three]
  linear_combination identity

theorem determinant_of_quadricPair [IsAlgClosed k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (cubic : F.IsHomogeneous 3) (irr : Irreducible T.quadric) (s : k)
    (on : ∀ x, eval x T.quadric=0 → eval x F=s*eval x T.adjugatePair) :
    ∃ L : Vec k n →ₗ[k] Mat k 3, ∀ x, eval x F=(L x).det :=
  (T.determinantWithMinor_of_quadricPair cubic irr s on).forget

/-- Every singular two-by-two block has a Segre parameter, including
the zero block. No extension of the field is needed. -/
theorem segreBlock_parameters (a b c d : k) (q : a*d-b*c=0) :
    ∃ u v w z : k, a=u*w ∧ b=u*z ∧ c=v*w ∧ d=v*z := by
  by_cases na : a=0
  · rw [na,zero_mul,zero_sub,neg_eq_zero] at q
    rcases mul_eq_zero.mp q with nb|nc
    · exact ⟨0,1,c,d,by simp [na],by simp [nb],by simp,by simp⟩
    · exact ⟨b,d,0,1,by simp [na],by simp,by simp [nc],by simp⟩
  · refine ⟨a,c,1,b/a,by simp,by field_simp,by simp,?_⟩
    field_simp
    linear_combination q

/-- Every symmetric rank-at-most-one block over an algebraically
closed field lifts to the conic square parametrization. -/
theorem conicBlock_parameters [IsAlgClosed k] (a b d : k) (q : a*d-b*b=0) :
    ∃ u v : k, a=u*u ∧ b=u*v ∧ d=v*v := by
  by_cases na : a=0
  · have nb : b=0 := by
      rw [na,zero_mul,zero_sub,neg_eq_zero] at q
      exact (mul_self_eq_zero.mp q)
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq d (n:=2) (by decide)
    exact ⟨0,v,by simp [na],by simp [nb],by simpa only [pow_two] using hv.symm⟩
  · obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq a (n:=2) (by decide)
    have nz : u≠0 := fun h ↦ na (by simpa [h] using hu.symm)
    refine ⟨u,b/u,by simpa only [pow_two] using hu.symm,by field_simp,?_⟩
    rw [←hu] at q
    field_simp
    linear_combination q

end ScrollMatrixBlock
end DimensionGrowth
