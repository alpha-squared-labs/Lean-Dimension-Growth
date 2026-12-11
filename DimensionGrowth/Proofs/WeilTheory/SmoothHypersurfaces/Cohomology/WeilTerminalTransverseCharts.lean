/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryChartClosure
public import TauCeti.Algebra.MvPolynomial.Equiv

/-! The two residual transverse equations in the actual two-coordinate
chart over the coefficient ring carrying the transverse variable. -/
@[expose] public noncomputable section
open MvPolynomial Algebra
namespace DimensionGrowth.WeilDeformation

variable (R : Type) [CommRing R]
private abbrev parameterExchange (σ : Type) :=
  (optionEquivRight R σ).symm.trans (optionEquivLeft R σ)

private theorem parameterExchange_t (σ : Type) :
    parameterExchange R σ (C (Polynomial.X : Polynomial R)) = Polynomial.X := by
  change optionEquivLeft R σ ((optionEquivRight R σ).symm _) = _
  rw [(optionEquivRight R σ).symm_apply_eq.mpr (optionEquivRight_X_none ..).symm,optionEquivLeft_X_none]

private theorem smoothQuotientTransport {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (f : A) (g : B) (eq : e f = g) (h : Algebra.Smooth R (B ⧸ Ideal.span {g})) :
    Algebra.Smooth R (A ⧸ Ideal.span {f}) :=
  Algebra.Smooth.of_equiv (Ideal.quotientEquivAlg (Ideal.span {f}) (Ideal.span {g}) e
    (by rw [Ideal.map_span,Set.image_singleton]; exact congrArg (fun x : B ↦ Ideal.span {x}) eq.symm)).symm

/-- On any coordinate face the residual equation is a graph or the graph
of the inverse of a polynomial, including the empty principal open when
that polynomial is zero. Both are smooth over the original base. -/
theorem transverseParametricSmooth {σ : Type} [Finite σ] (N : MvPolynomial σ R) :
    let V := MvPolynomial σ (Polynomial R)
    let t : V := C Polynomial.X
    let M : V := map Polynomial.C N
    Algebra.Smooth R (V ⧸ Ideal.span {t-M}) ∧ Algebra.Smooth R (V ⧸ Ideal.span {t*M-1}) := by
  intro V t M
  let e := parameterExchange R σ
  have eqM : e M = Polynomial.C N := e.toEquiv.eq_symm_apply.mp
    (optionEquivRight_optionEquivLeft_symm_C N).symm
  have smooth : Algebra.Smooth R (Localization.Away N) := Algebra.Smooth.comp R (MvPolynomial σ R) _
  constructor
  · apply smoothQuotientTransport R e (t-M) (Polynomial.X-Polynomial.C N) _
      (Algebra.Smooth.of_equiv ((Polynomial.quotientSpanXSubCAlgEquiv N).restrictScalars R).symm)
    rw [map_sub,eqM,show e t = Polynomial.X from parameterExchange_t R σ]
  · let u := (uniqueAlgEquiv (MvPolynomial σ R) Unit).symm
    let uR := u.restrictScalars R
    apply smoothQuotientTransport R (e.trans uR) (t*M-1) (C N*X ()-1) _
      (Algebra.Smooth.of_equiv ((IsLocalization.Away.mvPolynomialQuotientEquiv (Localization.Away N) N).restrictScalars R).symm)
    change u (e (t*M-1)) = _
    rw [map_sub,map_mul,eqM,show e t = Polynomial.X from parameterExchange_t R σ,map_one,map_sub,map_mul,map_one]
    have x : u Polynomial.X = X () := by apply (uniqueAlgEquiv (MvPolynomial σ R) Unit).injective; simp [u,uniqueAlgEquiv]
    have c : u (Polynomial.C N) = C N := u.commutes N
    rw [x,c,mul_comm]

/-- Both possible strict-transform equations are smooth in the displayed
chart rings over the original coefficient base. -/
theorem transverseTerminalChartSmooth (a b : ℕ) :
    let V := Poly (Polynomial R) 2
    let t : V := C Polynomial.X
    let M : V := X 0 ^ a * X 1 ^ b
    Algebra.Smooth R (V ⧸ Ideal.span {t-M}) ∧ Algebra.Smooth R (V ⧸ Ideal.span {t*M-1}) := by
  intro V t M
  have h := transverseParametricSmooth R ((X 0 : Poly R 2)^a*(X 1)^b)
  have eq : map Polynomial.C ((X 0 : Poly R 2)^a*(X 1)^b) = M := by
    simp only [M,map_mul,map_pow,map_X]
  dsimp only at h
  rw [eq] at h
  exact h

end DimensionGrowth.WeilDeformation
