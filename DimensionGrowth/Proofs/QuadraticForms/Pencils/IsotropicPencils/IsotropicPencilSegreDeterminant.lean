/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSmoothQuadricImage
import Mathlib.Algebra.MvPolynomial.Funext

/-! A smooth quadric image with four essential normal coordinates has
two complementary base planes after base extension. When the residual
cubic vanishes along the full base, a shear exhibits the rank-one
determinant section, without a Hessian bound on the cubic. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

/-- The source and output changes to Segre coordinates transport the
residual by the same source map. -/
theorem smoothQuadric_standardFrame {F : Poly k n} (M : NormalForms k 4 4) (model : M.hasModel F)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    {P : Poly k 4}
    (hom : P.IsHomogeneous 2) (smooth : (quadricHessian k 4 P).det≠0) (rel : aeval M.outputs P=0) :
    ∃ (H : NormalForms k 4 4) (e g : Vec k 4 ≃ₗ[k] Vec k 4),H.hasModel F ∧
      (∀ x,H.mapValue x=segreFourValues x) ∧ (∀ x,H.mapValue x=e (M.mapValue (g.symm x))) ∧
      H.residual=linearPullback g.symm.toLinearMap M.residual := by
  obtain ⟨e,std⟩ := quadric_equivalentSegre hom smooth
  obtain ⟨N,pres,each,res,values⟩ := fourOutput_changeFrame M model essential e
  have identity : N.outputs 0*N.outputs 3=N.outputs 1*N.outputs 2 := by
    apply MvPolynomial.funext
    intro x
    have point := congrArg (aeval (R:=k) x) rel
    rw [comp_aeval_apply,map_zero] at point
    have zero : eval (M.mapValue x) P=0 := point
    rw [std,←values,sub_eq_zero] at zero
    simpa only [map_mul,NormalForms.mapValue] using zero
  obtain ⟨H,g,frame,normal,residual,standard⟩ := quaternaryNormal_standardSegreFrame N pres each identity
  exact ⟨H,e,g,frame,standard,fun x ↦ (normal x).trans (values _),res ▸ residual⟩

/-- A smooth image with essential outputs and vanishing residual on the
whole base gives the rank-one determinant model in the original variables. -/
theorem smoothQuadric_base_determinantSection {F : Poly k n} (M : NormalForms k 4 4) (model : M.hasModel F)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    (van : ∀ x,M.mapValue x=0 → eval x M.residual=0) {P : Poly k 4}
    (hom : P.IsHomogeneous 2) (smooth : (quadricHessian k 4 P).det≠0) (rel : aeval M.outputs P=0) :
    determinantSection F 1 := by
  obtain ⟨H,e,g,frame,standard,values,residual⟩ := smoothQuadric_standardFrame M model essential hom smooth rel
  have base (x : Vec k 4) (hx : segreFourValues x=0) : eval x H.residual=0 := by
    rw [residual,eval_linearPullback]
    apply van
    apply e.injective
    change e (M.mapValue (g.symm x))=e 0
    rw [←values x,standard,hx,map_zero]
  apply trilinearFour_determinantSection (normalModel_segreTrilinear_of_base H frame standard ?_)
  exact fun x ↦ ⟨base _ (by simp [segreFourValues]),base _ (by simp [segreFourValues])⟩

/-- The residual cubic vanishes on both rulings of the base of an
essential quaternary normal system with smooth quadric image. -/
@[expose] def NormalForms.smoothSegreBase {E : Type} [Field E] (M : NormalForms E 4 4) : Prop :=
  (∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0) ∧ (∀ x,M.mapValue x=0 → eval x M.residual=0) ∧
    ∃ P : Poly E 4,P.IsHomogeneous 2 ∧ (quadricHessian E 4 P).det≠0 ∧ aeval M.outputs P=0

theorem smoothSegreBase_sharp_of_determinant (K : Type) [Field K] [NumberField K] (n : ℕ)
    (bound : sharp K n (fun F _ ↦ determinantSection (geometric F) 1)) :
    sharp K n (fun F _ ↦ geomNormal F 4 4 NormalForms.smoothSegreBase) := by
  obtain ⟨C,pos,count⟩ := bound
  refine ⟨C,pos,?_⟩
  rintro F geo B two ⟨M,model,ess,van,P,hom,nd,rel⟩
  exact count F geo B two (smoothQuadric_base_determinantSection M model ess van hom nd rel)

end DimensionGrowth
