/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Residual equations of a fixed binary slope. In a linear frame the
distinguished heavy coordinate is `X 0`, and `X s.succ` is the scalar
along the slope. A nonexceptional section is geometrically integral
after removing its common scalar factor. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def binarySlopeForm {k : Type} [Field k] {n : ℕ} (s : Fin n) (r : ℕ) (P : Poly k n) : Poly k (n+1) :=
  X s.succ^r*X 0+rename Fin.succ P

private theorem slopeIrreducible {k : Type} [Field k] {n : ℕ} (s : Fin n) (r : ℕ) {P : Poly k n}
    (primitive : ¬X s∣P) : Irreducible (binarySlopeForm s r P) := by
  let e := finSuccEquiv k n
  have constant (f : Poly k n) : e (rename Fin.succ f)=Polynomial.C f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [e,finSuccEquiv_apply]
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp => simp [map_mul,hp,e,finSuccEquiv_X_succ]
  apply (MulEquiv.irreducible_iff e.toMulEquiv).mp
  change Irreducible (e (X s.succ^r*X 0+rename Fin.succ P))
  rw [map_add,map_mul,map_pow,constant]
  change Irreducible ((finSuccEquiv k n (X s.succ))^r*finSuccEquiv k n (X 0)+Polynomial.C P)
  rw [finSuccEquiv_X_succ,finSuccEquiv_X_zero,← map_pow]
  exact Polynomial.irreducible_C_mul_X_add_C (pow_ne_zero _ (X_ne_zero _))
    (((prime_X (R:=k) (i:=s)).irreducible.isRelPrime_iff_not_dvd.mpr primitive).pow_left)

private theorem variable_not_dvd_map {k l : Type} [Field k] [Field l] (f : k →+* l) {n : ℕ}
    (s : Fin n) {P : Poly k n} (primitive : ¬X s∣P) : ¬X s∣map f P := by
  intro dv
  apply primitive
  rw [X_dvd_iff_modMonomial_eq_zero] at dv ⊢
  ext a
  by_cases low : Finsupp.single s 1≤a
  · simp [coeff_modMonomial_of_le _ low]
  · have zero := congrArg (fun p : Poly l n ↦ p.coeff a) dv
    rw [coeff_modMonomial_of_not_le _ low,coeff_map] at zero
    change f (P.coeff a)=0 at zero
    rw [coeff_modMonomial_of_not_le _ low]
    change P.coeff a=0
    exact f.injective (zero.trans f.map_zero.symm)

/-- A primitive linear polynomial in the distinguished heavy coordinate
with leading coefficient a power of the scalar is geometrically integral. -/
theorem binarySlopeForm_geo {k : Type} [Field k] {n : ℕ} (s : Fin n) (r : ℕ) {P : Poly k n}
    (hom : P.IsHomogeneous (r+1)) (primitive : ¬X s∣P) : geoForm (r+1) (binarySlopeForm s r P) := by
  refine ⟨((isHomogeneous_X_pow s.succ r).mul (isHomogeneous_X k 0)).add hom.rename_isHomogeneous,?_⟩
  change Irreducible (map (algebraMap k (Alg k)) (X s.succ^r*X 0+rename Fin.succ P))
  rw [map_add,map_mul,map_pow,map_X,map_X,map_rename]
  exact slopeIrreducible s r (variable_not_dvd_map _ s primitive)

/-- If the section does not vanish to order two along the common codimension
two space, its residual equation is either an integral cubic or an integral
quadric. The displayed polynomial factorization is over the original field. -/
theorem binarySlopeForm_cubicOrQuadric {k : Type} [Field k] {n : ℕ} (s : Fin n) {P : Poly k n}
    (hom : P.IsHomogeneous 3) (simple : ¬X s^2∣P) :
    geoForm 3 (binarySlopeForm s 2 P) ∨ ∃ Q : Poly k (n+1),geoForm 2 Q ∧
      binarySlopeForm s 2 P=X s.succ*Q := by
  by_cases dv : X s∣P
  · obtain ⟨R,eq⟩ := dv
    have primitive : ¬X s∣R := by
      rintro ⟨f,h⟩
      exact simple ⟨f,by rw [eq,h,pow_two,mul_assoc]⟩
    have quad : R.IsHomogeneous 2 := by
      let a := Finsupp.single s 1
      have quotient : divMonomial P a=R := by rw [eq]; exact divMonomial_monomial_mul ..
      intro b nonzero
      have coef : P.coeff (a+b)≠0 := by simpa only [← coeff_divMonomial a P b,quotient] using nonzero
      have total : (a+b).degree=3 := by rw [Finsupp.degree_eq_weight_one]; exact hom coef
      simp only [map_add,a,Finsupp.degree_single] at total
      change Finsupp.weight (fun _ : Fin n ↦ (1:ℕ)) b=2
      rw [← Finsupp.degree_eq_weight_one]
      omega
    refine Or.inr ⟨binarySlopeForm s 1 R,binarySlopeForm_geo s 1 quad primitive,?_⟩
    simp only [binarySlopeForm,eq,map_mul,rename_X,pow_one,pow_two,mul_add,mul_assoc]
  · exact Or.inl (binarySlopeForm_geo s 2 hom dv)

end DimensionGrowth
