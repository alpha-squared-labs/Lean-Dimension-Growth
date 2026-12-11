/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.QuadraticLevelDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Gradient levels and nonzero proportional gradients in polar
intersections. All dimensions are affine cone dimensions. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (3 : k)] {n : ℕ}

/-- Every affine level of the gradient has dimension at most that of
the singular cone, including cubics with dependent partials. -/
theorem cubicGradient_level_dimension {F : Poly k n} (hom : F.IsHomogeneous 3) (y : Vec k n) :
    affineDim {x | gradientAt F x=y} ≤ affineDim (singularCone F) := by
  apply (quadraticLevel_dimension_le_zero (fun i ↦ pderiv i F) (fun _ ↦ hom.pderiv) y).trans
  apply affineDim_mono
  intro x hx
  have vanish (i : Fin n) : eval x (pderiv i F)=0 := congrFun hx i
  have euler := congrArg (eval x) hom.sum_X_mul_pderiv
  simp only [map_sum,map_mul,vanish,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat] at euler
  exact ⟨(mul_eq_zero.mp euler.symm).resolve_left (NeZero.ne (3:k)),vanish⟩

/-- Completing the square in the quadratic gradient expresses x as
a scalar multiple of y+h for y in the fixed level grad(y)=grad(h). -/
theorem proportionalCubicGradients_dimension [NeZero (2 : k)] {F : Poly k n} (hom : F.IsHomogeneous 3) (h : Vec k n) :
    affineDim {x | ∃ c : k, c≠0 ∧ hessian F h *ᵥ x=c • gradientAt F x} ≤
      affineDim (singularCone F)+1 := by
  let S := {y | gradientAt F y=gradientAt F h}
  let f (i : Fin n) : Poly k (n+1) := X (Fin.last n) * (X (i.castAdd 1) + C (h i))
  apply (affineDim_mono (T := parametrizedImage S f) ?_).trans
    ((parametrizedImage_dimension S f).trans (add_le_add_left (cubicGradient_level_dimension hom _) 1))
  rintro x ⟨c,nc,pair⟩
  refine ⟨-h+c • x,?_,fun _ ↦ c⁻¹,?_⟩
  · have negH : hessian F (-h) = -hessian F h := by simp only [←cubicHessianMap_apply hom,map_neg]
    have negG : gradientAt F (-h)=gradientAt F h := by
      simpa using cubicGradient_smul hom (-1 : k) h
    change gradientAt F (-h+c • x)=gradientAt F h
    rw [cubicGradient_add hom,negG,negH,neg_mulVec,mulVec_smul,pair,cubicGradient_smul hom,smul_smul,←sq]
    abel
  · funext i
    have tail : Fin.append (-h+c • x) (fun _ : Fin 1 ↦ c⁻¹) (Fin.last n) = c⁻¹ :=
      Fin.append_right (-h+c • x) (fun _ : Fin 1 ↦ c⁻¹) 0
    simp [f,tail,Pi.smul_apply,smul_eq_mul,nc]

end DimensionGrowth
