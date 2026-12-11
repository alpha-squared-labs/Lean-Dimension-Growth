/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilTransverseCoordinate
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBihomogeneousPhaseEquation

/-! Smoothness of a hypersurface and its marked coordinate hyperplane on
the same Jacobian open, including rings over the full parameter space. -/
@[expose] public noncomputable section
open MvPolynomial Algebra
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R]

/-- Localizing a naive polynomial presentation at a square Jacobian minor
gives a standard smooth algebra of the complementary relative dimension. -/
theorem presentationSmoothAtJacobian {r a : ℕ} (g : Fin r → Poly R a) (s : Fin r → Fin a) (inj : Function.Injective s)
    (δ : Poly R a)
    (det : (PreSubmersivePresentation.naive (v:=g) s inj).jacobiMatrix.det = δ) :
    Algebra.IsStandardSmoothOfRelativeDimension (a-r) R
      (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) δ)) := by
  let A := Poly R a ⧸ Ideal.span (Set.range g)
  let d := Ideal.Quotient.mk (Ideal.span (Set.range g)) δ
  let B := Localization.Away d
  let E := PreSubmersivePresentation.naive (v:=g) s inj
  let L := PreSubmersivePresentation.localizationAway B d
  have jac : E.jacobian = d := by rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,det]; rfl
  have unit : IsUnit ((L.comp E).jacobian) := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,jac,
      show L.jacobian = algebraMap A B d from PreSubmersivePresentation.localizationAway_jacobian d,Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit (S:=B) d).mul (IsLocalization.Away.algebraMap_isUnit (S:=B) d)
  exact SubmersivePresentation.isStandardSmoothOfRelativeDimension
    { __ := L.comp E, jacobian_isUnit := unit } (by simp [Presentation.dimension]; omega)

/-- On a nonvanishing partial in a direction distinct from the boundary
coordinate, both the hypersurface and its marked hyperplane are standard
smooth, with the expected consecutive relative dimensions. -/
theorem finiteRootTransversePatch {m : ℕ} (G : Poly R (m+2)) (s j : Fin (m+2)) (ne : s ≠ j) :
    let f : Fin 1 → Poly R (m+2) := fun _ ↦ G
    let g : Fin 2 → Poly R (m+2) := ![G, X s]
    Algebra.IsStandardSmoothOfRelativeDimension (m+1) R
      (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) (pderiv j G))) ∧
    Algebra.IsStandardSmoothOfRelativeDimension m R
      (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) (pderiv j G))) := by
  classical
  intro f g
  have inj : Function.Injective (![j,s] : Fin 2 → Fin (m+2)) := by
    intro x y eq
    fin_cases x <;> fin_cases y <;> simp_all
  constructor
  · apply presentationSmoothAtJacobian f (fun _ ↦ j) (fun _ _ _ ↦ Subsingleton.elim ..)
    rw [Matrix.det_fin_one,PreSubmersivePresentation.jacobiMatrix_naive]
  · apply presentationSmoothAtJacobian g ![j,s] inj
    simp [Matrix.det_fin_two,PreSubmersivePresentation.jacobiMatrix_naive,g,pderiv_X,ne]

end DimensionGrowth.WeilDeformation
