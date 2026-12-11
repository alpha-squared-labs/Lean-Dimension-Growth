/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootJacobianSmoothness

/-! On a coordinate face of a hypersurface the Jacobian minor obtained
by adjoining its coordinate equations is the original transverse partial. -/
@[expose] public noncomputable section
open MvPolynomial Algebra
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {n : ℕ}

private theorem terminalPresentationSmooth {r : ℕ} (g : Fin r → Poly R n)
    (s : Fin r → Fin n) (inj : Function.Injective s) (δ : Poly R n) (I : Ideal (Poly R n))
    (eq : Ideal.span (Set.range g) = I)
    (det : (PreSubmersivePresentation.naive (v:=g) s inj).jacobiMatrix.det = δ) :
    Algebra.Smooth R (Localization.Away (Ideal.Quotient.mk I δ)) := by
  subst I
  let h := presentationSmoothAtJacobian g s inj δ det
  let := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R:=R)
    (S:=Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) δ)) (n-r)
  infer_instance

theorem terminalHypersurfacePatch (G : Poly R n) (j : Fin n) :
    Algebra.Smooth R (Localization.Away (Ideal.Quotient.mk (Ideal.span {G}) (pderiv j G))) := by
  let g : Fin 1 → Poly R n := fun _ ↦ G
  apply terminalPresentationSmooth g (fun _ ↦ j) (fun _ _ _ ↦ Subsingleton.elim ..) _ _ (by simp [g])
  rw [Matrix.det_fin_one,PreSubmersivePresentation.jacobiMatrix_naive]

theorem terminalOneFacePatch (G : Poly R n) (j s : Fin n) (ne : j ≠ s) :
    Algebra.Smooth R (Localization.Away
      (Ideal.Quotient.mk (Ideal.span {G} ⊔ Ideal.span {X s}) (pderiv j G))) := by
  classical
  let g : Fin 2 → Poly R n := ![G, X s]
  have inj : Function.Injective (![j,s] : Fin 2 → Fin n) := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all
  apply terminalPresentationSmooth g ![j,s] inj
  · simp [g,Ideal.span_insert,sup_comm]
  · simp [g,PreSubmersivePresentation.jacobiMatrix_naive,Matrix.det_fin_two,pderiv_X,ne.symm]

theorem terminalTwoFacePatch (G : Poly R n) (j s t : Fin n) (js : j ≠ s)
    (jt : j ≠ t) (st : s ≠ t) :
    Algebra.Smooth R (Localization.Away
      (Ideal.Quotient.mk (Ideal.span {G} ⊔ Ideal.span {X s,X t}) (pderiv j G))) := by
  classical
  let g : Fin 3 → Poly R n := ![G,X s,X t]
  have inj : Function.Injective (![j,s,t] : Fin 3 → Fin n) := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all
  apply terminalPresentationSmooth g ![j,s,t] inj
  · simp [g,Matrix.range_cons,Ideal.span_insert,sup_assoc,sup_comm]
  · simp [g,PreSubmersivePresentation.jacobiMatrix_naive,Matrix.det_fin_three,pderiv_X,
      js,jt,st,Ne.symm]

end DimensionGrowth.WeilDeformation
