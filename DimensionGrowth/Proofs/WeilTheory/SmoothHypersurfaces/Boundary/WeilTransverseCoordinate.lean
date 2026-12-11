/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryCharts
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import TauCeti.Algebra.MvPolynomial.Equiv

/-! The affine change of coordinate `t = P(x)` is étale precisely on the
open needed at a transverse point. The calculation keeps the remaining
coordinates, contained in the coefficient ring, fixed. -/
@[expose] public noncomputable section
open AlgebraicGeometry Algebra
namespace DimensionGrowth.WeilDeformation
variable {R : Type} [CommRing R]
open Polynomial
private abbrev graphPoly (P : Polynomial R) : Poly (Polynomial R) 1 :=
  Polynomial.aeval (MvPolynomial.X 0) (P.map C) - MvPolynomial.C Polynomial.X

private abbrev switchGraph (R : Type) [CommRing R] :
    Poly (Polynomial R) 1 ≃+* Polynomial (Polynomial R) :=
  (MvPolynomial.uniqueAlgEquiv (Polynomial R) (Fin 1)).toRingEquiv.trans Polynomial.Bivariate.swap.toRingEquiv

private theorem toUnivariate (P : Polynomial (Polynomial R)) :
    MvPolynomial.uniqueAlgEquiv (Polynomial R) (Fin 1)
      (Polynomial.aeval (MvPolynomial.X 0) P) = P := by
  have eq : (MvPolynomial.uniqueAlgEquiv (Polynomial R) (Fin 1)).toAlgHom.comp
      (Polynomial.aeval (MvPolynomial.X 0)) = AlgHom.id (Polynomial R) (Polynomial (Polynomial R)) := by
    ext
    simp [MvPolynomial.uniqueAlgEquiv]
  exact DFunLike.congr_fun eq P

private theorem switchGraph_C (t : Polynomial R) : switchGraph R (MvPolynomial.C t) = t.map C := by
  change Polynomial.Bivariate.swap ((MvPolynomial.uniqueAlgEquiv _ _) (algebraMap (Polynomial R) _ t)) = _
  rw [AlgEquiv.commutes]
  exact Polynomial.Bivariate.swap_C t

private theorem switchGraph_eq (P : Polynomial R) : switchGraph R (graphPoly P) = C P - Polynomial.X := by
  simp only [graphPoly,map_sub,switchGraph_C,Polynomial.map_X]
  change Polynomial.Bivariate.swap ((MvPolynomial.uniqueAlgEquiv _ _) _) - Polynomial.X = _
  rw [toUnivariate,Polynomial.Bivariate.swap_map_C]

private theorem switchGraph_deriv (P : Polynomial R) :
    switchGraph R (MvPolynomial.pderiv 0 (graphPoly P)) = C P.derivative := by
  simp only [graphPoly,map_sub,MvPolynomial.pderiv_C,sub_zero,Derivation.map_aeval,
    MvPolynomial.pderiv_X_self,smul_eq_mul,mul_one,Polynomial.derivative_map]
  change Polynomial.Bivariate.swap ((MvPolynomial.uniqueAlgEquiv _ _) _) = _
  rw [toUnivariate,Polynomial.Bivariate.swap_map_C]

private def graphQuotientEquiv (P : Polynomial R) :
    (Poly (Polynomial R) 1 ⧸ Ideal.span {graphPoly P}) ≃+* Polynomial R :=
  (Ideal.quotientEquiv _ (Ideal.span {Polynomial.X - C P}) (switchGraph R) (by
    rw [Ideal.map_span,Set.image_singleton]
    change Ideal.span {_} = Ideal.span {(switchGraph R) (graphPoly P)}
    rw [switchGraph_eq,← neg_sub (Polynomial.X) (C P),Ideal.span_singleton_neg])).trans
      (Polynomial.quotientSpanXSubCAlgEquiv P).toRingEquiv

private theorem graphQuotientEquiv_mk (P : Polynomial R) (f : Poly (Polynomial R) 1) :
    graphQuotientEquiv P (Ideal.Quotient.mk _ f) = (switchGraph R f).eval P := rfl

private theorem etaleAwayPartial {A : Type} [CommRing A] (f : Poly A 1) (B : Type) [CommRing B]
    [Algebra (Poly A 1 ⧸ Ideal.span {f}) B]
    [IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv 0 f)) B] :
    RingHom.Etale ((algebraMap (Poly A 1 ⧸ Ideal.span {f}) B).comp (algebraMap A (Poly A 1 ⧸ Ideal.span {f}))) := by
  let v : Fin 1 → Poly A 1 := fun _ ↦ f
  have eq : Ideal.span {f} = Ideal.span (Set.range v) := by simp [v,Set.range_const]
  revert ‹Algebra (Poly A 1 ⧸ Ideal.span {f}) B›
  rw [eq]
  intro alg loc
  let Q := Poly A 1 ⧸ Ideal.span (Set.range v)
  let δ := Ideal.Quotient.mk (Ideal.span (Set.range v)) (MvPolynomial.pderiv 0 f)
  let E := Algebra.PreSubmersivePresentation.naive (v := v) id Function.injective_id
  have det : E.jacobian = δ := by
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,Matrix.det_fin_one,
      PreSubmersivePresentation.jacobiMatrix_naive]
    rfl
  let L := Algebra.PreSubmersivePresentation.localizationAway B δ
  let : Algebra A B := ((algebraMap Q B).comp (algebraMap A Q)).toAlgebra
  have tower : IsScalarTower A Q B := IsScalarTower.of_algebraMap_eq' (R := A) (S := Q) (A := B) rfl
  have unit : IsUnit ((L.comp E).jacobian) := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,det,
      show L.jacobian = algebraMap Q B δ from PreSubmersivePresentation.localizationAway_jacobian δ,Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) δ).mul (IsLocalization.Away.algebraMap_isUnit (S := B) δ)
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 A B :=
    Algebra.SubmersivePresentation.isStandardSmoothOfRelativeDimension
      { __ := L.comp E, jacobian_isUnit := unit } (by simp [Algebra.Presentation.dimension])
  exact (inferInstance : Algebra.Etale A B)

/-- The actual affine substitution `t ↦ P(x)`, restricted in the source
to `D(P'(x))`, is an étale morphism for any commutative coefficient ring. -/
theorem transverseCoordinateEtale (P : Polynomial R) :
    RingHom.Etale ((algebraMap (Polynomial R) (Localization.Away P.derivative)).comp
      (Polynomial.aeval (R := R) P).toRingHom) := by
  let J := Ideal.span {graphPoly P}
  let Q := Poly (Polynomial R) 1 ⧸ J
  let E := graphQuotientEquiv P
  let B := Localization.Away P.derivative
  let q : Poly (Polynomial R) 1 →+* Q := Ideal.Quotient.mk J
  let δ := MvPolynomial.pderiv 0 (graphPoly P)
  have mapped : E (q δ) = P.derivative := by
    rw [graphQuotientEquiv_mk,switchGraph_deriv,Polynomial.eval_C]
  let : Algebra Q B := ((algebraMap (Polynomial R) B).comp E.toRingHom).toAlgebra
  have loc : IsLocalization.Away (q δ) B := IsLocalization.of_ringEquiv_left E
    (M₁ := Submonoid.powers P.derivative) (by rw [Submonoid.map_powers,mapped]) (fun _ ↦ rfl)
  have et := etaleAwayPartial (graphPoly P) B
  convert et using 1
  apply RingHom.ext
  intro t
  change algebraMap (Polynomial R) B ((Polynomial.aeval (R := R) P) t) =
    algebraMap (Polynomial R) B (E (q (MvPolynomial.C t)))
  rw [graphQuotientEquiv_mk,switchGraph_C]
  simp [Polynomial.aeval_def,Polynomial.eval_map]

/-- The affine coordinate map obtained by replacing the coordinate indexed
by `i` with `F` and keeping all other coordinates fixed. -/
def transverseSubstitution {n : ℕ} (i : Fin (n+1)) (F : Poly R (n+1)) :
    Poly R (n+1) →ₐ[R] Poly R (n+1) :=
  MvPolynomial.aeval (Function.update MvPolynomial.X i F)

private theorem transverseSubstitution_univariate {n : ℕ} (i : Fin (n+1)) (F G : Poly R (n+1)) :
    let E := MvPolynomial.finSuccEquiv' R i
    E (transverseSubstitution i F G) = Polynomial.aeval (R := Poly R n) (E F) (E G) := by
  intro E
  induction G using MvPolynomial.induction_on with
  | C c => simp [E,transverseSubstitution,MvPolynomial.finSuccEquiv'_C]
  | add f g hf hg => simp [hf,hg]
  | mul_X f j hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul]
    congr 1
    obtain rfl | ⟨j,rfl⟩ := Fin.eq_self_or_eq_succAbove i j <;>
      simp [E,transverseSubstitution,MvPolynomial.finSuccEquiv'_X_self,MvPolynomial.finSuccEquiv'_X_succAbove]

/-- A polynomial can replace any one affine coordinate on the principal
open where its partial derivative in that direction is invertible.
This is a morphism from the actual localized affine space. -/
theorem transverseAffineCoordinateEtale {n : ℕ} (i : Fin (n+1)) (F : Poly R (n+1)) :
    RingHom.Etale ((algebraMap (Poly R (n+1)) (Localization.Away (MvPolynomial.pderiv i F))).comp
      (transverseSubstitution i F).toRingHom) := by
  let E := (MvPolynomial.finSuccEquiv' R i).toRingEquiv
  let L := Localization.Away (MvPolynomial.pderiv i F)
  let L' := Localization.Away (E F).derivative
  have transport : (Submonoid.powers (MvPolynomial.pderiv i F)).map E.toMonoidHom = Submonoid.powers (E F).derivative := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers (MvPolynomial.finSuccEquiv'_pderiv F i)
  let e := IsLocalization.ringEquivOfRingEquiv L L' E transport
  let u := (algebraMap (Polynomial (Poly R n)) L').comp (Polynomial.aeval (R := Poly R n) (E F)).toRingHom
  have hu : u.Etale := transverseCoordinateEtale (E F)
  have eq : (algebraMap (Poly R (n+1)) L).comp (transverseSubstitution i F).toRingHom =
      e.symm.toRingHom.comp (u.comp E.toRingHom) := by
    apply RingHom.ext
    intro a
    apply e.injective
    change e (algebraMap _ L (transverseSubstitution i F a)) = e (e.symm (u (E a)))
    rw [RingEquiv.apply_symm_apply,IsLocalization.ringEquivOfRingEquiv_eq]
    exact congrArg (algebraMap _ L') (transverseSubstitution_univariate i F a)
  rw [eq]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _
    (.of_bijective E.bijective) hu) (.of_bijective e.symm.bijective)

end DimensionGrowth.WeilDeformation
