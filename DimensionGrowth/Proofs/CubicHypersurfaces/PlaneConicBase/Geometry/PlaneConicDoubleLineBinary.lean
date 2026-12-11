/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicDoubleLineRadical
public import DimensionGrowth.Proofs.Algebra.Polynomials.SquarefreeBoundaryQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import TauCeti.Algebra.Squarefree
import Mathlib.Algebra.MvPolynomial.Funext

/-! The cubic on the original rank-one polar radical factors through
its binary quotient. Geometric squarefreeness of this binary cubic is
independent of the chosen quotient coordinates. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Over a fixed ground field, any full frame of the binary quotient
gives the same test for geometric squarefreeness. -/
theorem binarySquarefreeOn_iff_frame {K : Type} [Field K] [CharZero K] {n : ℕ} (F : Poly K n)
    (U W : Submodule K (Vec K n)) (f : W →ₗ[K] Vec K 2) (G : Poly K 2)
    (onto : Function.Surjective f) (hom : G.IsHomogeneous 3)
    (ker : ∀ x : W,f x=0 ↔ x.val∈U) (values : ∀ x : W,eval x.val F=eval (f x) G) :
    binarySquarefreeOn F U W ↔ Squarefree (geometric G) := by
  constructor
  · rintro ⟨g,J,sur,sq,_,_,ker',values'⟩
    have kerEq : f.ker=g.ker := Submodule.ext fun x ↦ (ker x).trans (ker' x).symm
    let T := (f.quotKerEquivOfSurjective onto).symm.trans
      ((Submodule.quotEquivOfEq f.ker g.ker kerEq).trans (g.quotKerEquivOfSurjective sur))
    have comm (x) : T (f x)=g x := by simp [T,Submodule.quotEquivOfEq_mk]
    have eq : G=linearPullback T.toLinearMap J := MvPolynomial.funext fun x ↦ by
      obtain ⟨z,rfl⟩ := onto x
      rw [eval_linearPullback,LinearEquiv.coe_toLinearMap,comm,←values z,←values' z]
    let M := (T.toLinearMap.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
    have ontoM := geometricQuotient_surjective T.toLinearMap T.surjective
    let E := LinearEquiv.ofBijective M ⟨M.injective_iff_surjective.mpr ontoM,ontoM⟩
    let P := AlgEquiv.ofAlgHom (linearPullback E.toLinearMap) (linearPullback E.symm.toLinearMap)
      (by ext J : 1; exact MvPolynomial.funext fun x ↦ by simp [eval_linearPullback])
      (by ext J : 1; exact MvPolynomial.funext fun x ↦ by simp [eval_linearPullback])
    have result : geometric G=P (geometric J) := by
      rw [eq]
      exact linearPullback_baseChange (algebraMap K (Alg K)) T.toLinearMap J
    exact result ▸ (TauCeti.squarefree_map_iff P).mpr sq
  · intro sq
    exact ⟨f,G,onto,sq,hom,fun zero ↦ sq.ne_zero (by rw [geometric,zero,map_zero]),ker,values⟩

/-- Any descended double-line flag has an original binary cubic on
W/U, including the identically zero residual. -/
theorem planeConicFive_doubleLine_binaryForm {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun Q ↦ Q.vanishesOnPlaneConic r)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n)
    (W : Submodule K (Vec K n)) (flag : PlaneConicPolarRadicalFlag F W 1) :
    let U := planeConicNormalKernel F
    ∃ (f : W →ₗ[K] Vec K 2) (G : Poly K 2), Function.Surjective f ∧ G.IsHomogeneous 3 ∧
      (∀ x : W,f x=0 ↔ x.val∈U) ∧ (∀ x : W,eval x.val F=eval (f x) G) ∧
      (binarySquarefreeOn F U W ↔ Squarefree (geometric G)) := by
  intro U
  obtain ⟨_,_,_,_,_,_,_,_,_,_,du,_,_,_,_,_⟩ := planeConicFive_minimalKernelFrame F hom shape minimal
  change finrank K U+4=n at du
  have dw := flag.codimension
  obtain ⟨L,G,cubic,onto,ker,value⟩ := translation_quotientForm hom U W flag.kernel_le
    (show finrank K U+2=finrank K W by omega) flag.translation
  exact ⟨L.comp W.subtype,G,onto,cubic,fun x ↦ ker x.val x.property,fun x ↦ value x.val x.property,
    binarySquarefreeOn_iff_frame F U W _ G onto cubic (fun x ↦ ker x.val x.property) (fun x ↦ value x.val x.property)⟩

/-- A surjective change of ambient coordinates retains the same
binary quotient cubic in both directions. -/
theorem binarySquarefreeOn_surjectivePullback {K : Type} [Field K] {n m : ℕ} (L : Vec K n →ₗ[K] Vec K m)
    (onto : Function.Surjective L) (F : Poly K m) (U W : Submodule K (Vec K m)) :
    binarySquarefreeOn (linearPullback L F) (U.comap L) (W.comap L) ↔ binarySquarefreeOn F U W := by
  let S := W.comap L
  let q := (L.comp S.subtype).codRestrict W fun x ↦ x.property
  have sur : Function.Surjective q := by
    intro y
    obtain ⟨x,eq⟩ := onto y.val
    exact ⟨⟨x,show L x∈W from eq ▸ y.property⟩,Subtype.ext eq⟩
  constructor
  · rintro ⟨f,G,full,sq,hom,nz,ker,values⟩
    obtain ⟨J,right⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
    have sec (y : W) : q (J y)=y := DFunLike.congr_fun right y
    have lift (y : W) : L (J y).val=y.val := congrArg Subtype.val (sec y)
    have same (x : S) : f x=f (J (q x)) := sub_eq_zero.mp (by
      rw [←map_sub]
      apply (ker _).mpr
      change L (x.val-(J (q x)).val)∈U
      rw [map_sub,lift,show (q x).val=L x.val from rfl,sub_self]
      exact U.zero_mem)
    refine ⟨f.comp J,G,?_,sq,hom,nz,?_,?_⟩
    · intro y
      obtain ⟨x,hx⟩ := full y
      exact ⟨q x,(same x).symm.trans hx⟩
    · intro y
      exact (ker (J y)).trans (show L (J y).val∈U ↔ y.val∈U from lift y ▸ Iff.rfl)
    · intro y
      have form := values (J y)
      rwa [eval_linearPullback,lift] at form
  · rintro ⟨f,G,full,sq,hom,nz,ker,values⟩
    exact ⟨f.comp q,G,full.comp sur,sq,hom,nz,fun x ↦ ker (q x),
      fun x ↦ (eval_linearPullback L x.val F).trans (values (q x))⟩

end DimensionGrowth
