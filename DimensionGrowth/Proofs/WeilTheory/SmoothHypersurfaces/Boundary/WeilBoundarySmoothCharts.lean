/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBlowupChartPresentation
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.MvPolynomial.Localization

/-! Smoothness along the strict transform of the boundary equation on a
terminal coordinate chart, after the étale coordinate changes of (8.7). -/
@[expose] public noncomputable section
open MvPolynomial Algebra
namespace DimensionGrowth.WeilDeformation

variable {K : Type} [CommRing K]

private theorem smoothUnitPartial {P : Poly K 2} (i : Fin 2)
    (unit : IsUnit (Ideal.Quotient.mk (Ideal.span {P}) (pderiv i P))) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 K (Poly K 2 ⧸ Ideal.span {P}) := by
  let g : Fin 1 → Poly K 2 := fun _ ↦ P
  have eq : Ideal.span (Set.range g) = Ideal.span {P} := by simp [g,Set.range_const]
  rw [← eq] at unit ⊢
  let E := PreSubmersivePresentation.naive (v := g) (fun _ ↦ i) (fun _ _ _ ↦ Subsingleton.elim ..)
  have det : E.jacobiMatrix.det = pderiv i P := by
    rw [Matrix.det_fin_one,PreSubmersivePresentation.jacobiMatrix_apply]
    rfl
  exact SubmersivePresentation.isStandardSmoothOfRelativeDimension
    { __ := E
      jacobian_isUnit := by rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,det]; exact unit }
    (by simp [Presentation.dimension])

/-- When the two pole orders are coprime, the unit-numerator chart
`x^a y^b = 1` of the strict transform is smooth of relative dimension one.
This includes the leaves with an exponent zero. -/
theorem primitiveBoundarySmoothOfUnit (a b : ℕ) (unit : IsUnit (a : K) ∨ IsUnit (b : K)) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 K
      (Poly K 2 ⧸ Ideal.span {(X 0 : Poly K 2)^a*(X 1)^b-1}) := by
  let M : Poly K 2 := (X 0)^a*(X 1)^b
  let f := M-1
  let π := Ideal.Quotient.mk (Ideal.span {f})
  have rel : π M = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one π,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
  have partialUnit (i : Fin 2) (c : ℕ) (hc : IsUnit (c : K)) (h : X i*pderiv i f = (c : Poly K 2)*M) :
      IsUnit (π (pderiv i f)) := by
    have eq := congrArg π h
    simp only [map_mul,map_natCast,rel,mul_one] at eq
    apply isUnit_of_mul_isUnit_right (x := π (X i))
    rw [eq]
    exact_mod_cast (hc.map (algebraMap K (Poly K 2 ⧸ Ideal.span {f})))
  have power (i : Fin 2) (n : ℕ) : (X i : Poly K 2) * pderiv i ((X i)^n) = (n : Poly K 2) * (X i)^n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Derivation.leibniz_pow]
      simp [pderiv_X,pow_succ]
      ring
  have euler₀ : (X 0 : Poly K 2)*pderiv 0 f = a*M := by
    simp only [f,M,map_sub,pderiv_one,sub_zero,pderiv_mul]
    have z : pderiv (0 : Fin 2) ((X (1 : Fin 2) : Poly K 2)^b) = 0 := by simp [Derivation.leibniz_pow,pderiv_X]
    rw [z,mul_zero,add_zero]
    linear_combination (X 1)^b * power 0 a
  have euler₁ : (X 1 : Poly K 2)*pderiv 1 f = b*M := by
    simp only [f,M,map_sub,pderiv_one,sub_zero,pderiv_mul]
    have z : pderiv (1 : Fin 2) ((X (0 : Fin 2) : Poly K 2)^a) = 0 := by simp [Derivation.leibniz_pow,pderiv_X]
    rw [z,zero_mul,zero_add]
    linear_combination (X 0)^a * power 1 b
  rcases unit with ha | hb
  · exact smoothUnitPartial 0 (partialUnit 0 a ha euler₀)
  · exact smoothUnitPartial 1 (partialUnit 1 b hb euler₁)

private theorem coprime_exponent_unit (k : Type) [Field k] (a b : ℕ) (cop : a.Coprime b) :
    IsUnit (a : k) ∨ IsUnit (b : k) := by
  by_cases ha : (a : k) = 0
  · right
    apply isUnit_iff_ne_zero.mpr
    intro h
    obtain ⟨u,v,eq⟩ := (cop.cast : IsCoprime (a : k) (b : k))
    simp [ha,h] at eq
  · exact Or.inl (isUnit_iff_ne_zero.mpr ha)

/-- The unit equation is smooth over every coefficient algebra of the
ground field, including the entire coefficient space of the family. -/
theorem primitiveBoundarySmoothOver (k R : Type) [Field k] [CommRing R] [Algebra k R]
    (a b : ℕ) (cop : a.Coprime b) : Algebra.IsStandardSmoothOfRelativeDimension 1 R
      (Poly R 2 ⧸ Ideal.span {(X 0 : Poly R 2)^a*(X 1)^b-1}) := by
  apply primitiveBoundarySmoothOfUnit
  rcases coprime_exponent_unit k a b cop with h | h
  · exact Or.inl (by simpa using h.map (algebraMap k R))
  · exact Or.inr (by simpa using h.map (algebraMap k R))

theorem primitiveBoundarySmooth {k : Type} [Field k] (a b : ℕ) (cop : a.Coprime b) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 k
      (Poly k 2 ⧸ Ideal.span {(X 0 : Poly k 2)^a*(X 1)^b-1}) :=
  primitiveBoundarySmoothOfUnit a b (coprime_exponent_unit k a b cop)

/-- On a coordinate axis the primitive unit equation cuts out a single
reduced point or the empty scheme. The origin lies on neither boundary
intersection. The statement is polynomial, so it holds after any change
of the coefficient ring. -/
theorem primitiveBoundaryAxes {R : Type} [CommRing R] (a b : ℕ) (cop : a.Coprime b) :
    let f : Poly R 2 := (X 0)^a*(X 1)^b-1
    aeval (R := R) ![(0 : Poly R 1), X 0] f = (if a = 0 then X 0-1 else -1) ∧
      aeval (R := R) ![(X 0 : Poly R 1), 0] f = (if b = 0 then X 0-1 else -1) ∧
      eval (0 : Vec R 2) f = -1 := by
  intro f
  by_cases ha : a = 0
  · subst a
    have hb : b = 1 := by simpa using cop
    subst b; simp [f]
  by_cases hb : b = 0
  · subst b
    have h : a = 1 := by simpa using cop
    subst a; simp [f]
  simp [f,ha,hb,zero_pow]

/-- In the chart transverse to the leading hypersurface the numerator is
itself a coordinate `t`. The two possible orientations of a terminal
monomial `M` give `t=M` and `t M=1`. Their strict transforms are affine
space and a principal open of affine space, both smooth over the base. -/
theorem transverseBoundarySmooth {R : Type} [CommRing R] (a b : ℕ) :
    let A := Poly R 2
    let M : A := (X 0)^a*(X 1)^b
    Algebra.Smooth R (Polynomial A ⧸ Ideal.span {Polynomial.X-Polynomial.C M}) ∧
      Algebra.Smooth R (MvPolynomial Unit A ⧸ Ideal.span {C M*X ()-1}) := by
  intro A M
  let loc := Localization.Away M
  have : Algebra.Smooth R loc := Algebra.Smooth.comp R A loc
  exact ⟨Algebra.Smooth.of_equiv ((Polynomial.quotientSpanXSubCAlgEquiv M).restrictScalars R).symm,
    Algebra.Smooth.of_equiv ((IsLocalization.Away.mvPolynomialQuotientEquiv loc M).restrictScalars R).symm⟩

end DimensionGrowth.WeilDeformation
