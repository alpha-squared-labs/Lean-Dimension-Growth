/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryProjectionRankFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum

/-! The rational standard frame for a five-output rank-one centre.
All cubic monomials except the cube of the missing axis are absorbed
by one fixed linear shear of the five coefficient coordinates. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem fiveTernary_squareCentre_residualShear [NeZero (3:k)] (G : Poly k 3) (hom : G.IsHomogeneous 3) :
    ∃ (J : Vec k 3 →ₗ[k] Vec k 5) (κ : k), ∀ x,
      eval x G=dot (J x) (ternarySquareCentreMap x)+κ*(x 2)^3 := by
  let Q := {squareNormalForms k with residual:=G,cubic:=hom}
  obtain ⟨L,form⟩ := sixTernary_absorbCubic Q
  let d := L.toMatrix' 5
  let h (i : Fin 6) := (LinearMap.proj i : Vec k 6 →ₗ[k] k).comp L
  let z := (LinearMap.proj 2 : Vec k 3 →ₗ[k] k)
  let J := LinearMap.pi ![h 0,h 1,h 3,h 2+d 0 • z,h 4+d 1 • z]
  refine ⟨J,d 2,fun x ↦ ?_⟩
  have last : L x 5=d 0*x 0+d 1*x 1+d 2*x 2 := by
    simpa [d,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_assoc] using (congrFun (L.toMatrix'_mulVec x) 5).symm
  have val : Q.mapValue x=sixTernarySquare x := funext (square_eval x)
  rw [show eval x G=dot (L x) (Q.mapValue x) from form x,val]
  simp [J,h,z,dot,ternarySquareCentreMap,sixTernarySquare,Fin.sum_univ_succ,last]
  ring

private theorem squareFrame_of_shear (F : Poly k 8) (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3))
    (H : NormalForms k 3 5) (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual)
    (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (model : ∀ x,T (H.mapValue x)=ternarySquareCentreMap (S x)) (J : Vec k 3 →ₗ[k] Vec k 5) (κ : k)
    (res : ∀ x,eval x H.residual=dot (J (S x)) (ternarySquareCentreMap (S x))+κ*((S x) 2)^3) :
    ∃ E : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3),∀ a x,
      eval (E.symm (a,x)) F=dot a (ternarySquareCentreMap x)+κ*(x 2)^3 := by
  let D := rankTwoDualFrame T
  let B := LinearMap.fst k (Vec k 5) (Vec k 3)
  let N := S.toLinearMap.comp (LinearMap.snd k (Vec k 5) (Vec k 3))
  let U := ((D.toLinearMap.comp B)+J.comp N).prod N
  have onto : Function.Surjective U := by
    rintro ⟨a,x⟩
    refine ⟨(D.symm (a-J x),S.symm x),?_⟩
    change (D (D.symm (a-J x))+J (S (S.symm x)),S (S.symm x))=(a,x)
    simp
  let A := LinearEquiv.ofBijective U ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto,onto⟩
  let E := e.trans A
  refine ⟨E,?_⟩
  suffices raw : ∀ u,eval u F=dot (E u).1 (ternarySquareCentreMap (E u).2)+κ*((E u).2 2)^3 by
    intro a x; simpa using raw (E.symm (a,x))
  intro u
  let a := (e u).1
  let x := (e u).2
  have ev : eval u F=dot a (H.mapValue x)+eval x H.residual := by
    simpa only [a,x,Prod.mk.eta,e.symm_apply_apply] using form a x
  change eval u F=dot (D a+J (S x)) (ternarySquareCentreMap (S x))+κ*((S x) 2)^3
  rw [ev,res x,show dot (D a+J (S x)) (ternarySquareCentreMap (S x))=
    dot (D a) (ternarySquareCentreMap (S x))+dot (J (S x)) (ternarySquareCentreMap (S x)) from add_dotProduct ..,
    ←model,rankTwoDualFrame_pair,add_assoc]

/-- The two linear block changes and the cubic shear give a single
invertible change of all eight coordinates over the actual field. -/
theorem fiveTernary_rankOne_polynomialFrame [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (geom : geomNormal F 3 5 (ternaryProjectionRank 1)) :
    ∃ (E : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3)) (κ : k),∀ a x,
      eval (E.symm (a,x)) F=dot a (ternarySquareCentreMap x)+κ*(x 2)^3 := by
  obtain ⟨e,H,_,rank,_,_,_,form⟩ := fiveTernary_projectionRank_rationalFrame 1 F hom geom
  obtain ⟨S,T,model⟩ := fiveTernary_rankOne_coordinates H rank
  let G := linearPullback S.symm.toLinearMap H.residual
  obtain ⟨J,κ,shear⟩ := fiveTernary_squareCentre_residualShear G (homogeneous_linearPullback _ H.cubic)
  obtain ⟨E,frame⟩ := squareFrame_of_shear F e H form S T model J κ (fun x ↦ by
    simpa only [G,eval_linearPullback,LinearEquiv.coe_toLinearMap,S.symm_apply_apply] using shear (S x))
  exact ⟨E,κ,frame⟩

/-- A geometrically pure square centre has a pure frame over the
ground field. The shear is chosen in the same rational coordinates
that identify the five-dimensional free space. -/
theorem fiveTernary_rankOne_pureFrame [IsGalois k (Alg k)] [NeZero (2:k)] (F : Poly k 8)
    (hom : F.IsHomogeneous 3) (geom : geomNormal F 3 5 (fun M ↦ ternaryProjectionRank 1 M ∧ M.residual=0)) :
    ∃ E : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3),∀ a x,
      eval (E.symm (a,x)) F=dot a (ternarySquareCentreMap x) := by
  obtain ⟨M,present,rank,van⟩ := geom
  obtain ⟨e,H,_,hr,_,_,_,form,pure⟩ := fiveTernary_projectionRank_frameOfModel 1 F hom M present rank
  obtain ⟨B,bound⟩ := pure van
  obtain ⟨S,T,model⟩ := fiveTernary_rankOne_coordinates H hr
  let D := rankTwoDualFrame T
  let J := D.toLinearMap.comp (B.comp S.symm.toLinearMap)
  obtain ⟨E,frame⟩ := squareFrame_of_shear F e H form S T model J 0 (fun x ↦ by
    rw [zero_mul,add_zero,bound,←model]
    change _=dot (D (B (S.symm (S x)))) (T (H.mapValue x))
    rw [S.symm_apply_apply,rankTwoDualFrame_pair])
  exact ⟨E,fun a x ↦ by simpa using frame a x⟩

end DimensionGrowth
