/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The two original endpoints of an affine midpoint fibre. Proportional
gradients force their entire vector span onto the cubic. The displacement
then controls the gradient at a linear combination of the endpoints. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ} {F : Poly k n}

private theorem endpointEuler (hom : F.IsHomogeneous 3) (x : Vec k n) :
    x ⬝ᵥ gradientAt F x = 3 * eval x F := by
  simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
    using congrArg (eval x) hom.sum_X_mul_pderiv

/-- The two cross polars vanish, even for proportional or coincident endpoints. -/
theorem cubicEndpoint_crossPolars (hom : F.IsHomogeneous 3) {x z : Vec k n}
    (onX : eval x F = 0) (onZ : eval z F = 0) {a : k} (nz : a ≠ 0)
    (pair : gradientAt F z = a • gradientAt F x) :
    z ⬝ᵥ gradientAt F x = 0 ∧ x ⬝ᵥ gradientAt F z = 0 := by
  have first := endpointEuler hom x
  have last := endpointEuler hom z
  rw [onX,mul_zero] at first
  rw [onZ,mul_zero,pair,dotProduct_smul,smul_eq_mul] at last
  exact ⟨(mul_eq_zero.mp last).resolve_left nz,by rw [pair,dotProduct_smul,first,smul_zero]⟩

/-- The cubic vanishes on the full vector span of its two endpoints. -/
theorem cubicEndpoint_line [NeZero (2:k)] [NeZero (3:k)] (hom : F.IsHomogeneous 3) {x z : Vec k n}
    (onX : eval x F = 0) (onZ : eval z F = 0) {a : k} (nz : a ≠ 0)
    (pair : gradientAt F z = a • gradientAt F x) (s t : k) :
    eval (s • x + t • z) F = 0 := by
  obtain ⟨zx,xz⟩ := cubicEndpoint_crossPolars hom onX onZ nz pair
  rw [cubicResidue_addPolars hom,hom.eval_smul,hom.eval_smul]
  simp only [eval_polar_eq_dot_gradient,cubicGradient_smul hom,onX,onZ,mul_zero,add_zero]
  change 0 + (t • z) ⬝ᵥ (s^2 • gradientAt F x) + (s • x) ⬝ᵥ (t^2 • gradientAt F z) = 0
  simp only [smul_dotProduct,dotProduct_smul,zx,xz,smul_zero,add_zero]

private theorem endpointGradientSub [NeZero (2:k)] (hom : F.IsHomogeneous 3)
    (x z : Vec k n) (s : k) :
    gradientAt F (s • x - z) = s^2 • gradientAt F x - s • (hessian F x *ᵥ z) + gradientAt F z := by
  have negG : gradientAt F (-z) = gradientAt F z := by simpa using cubicGradient_smul hom (-1:k) z
  rw [sub_eq_add_neg,cubicGradient_add hom,cubicGradient_smul hom,negG,←cubicHessianMap_apply hom,
    map_smul,cubicHessianMap_apply hom,smul_mulVec,mulVec_neg,smul_neg,sub_eq_add_neg]

/-- For original endpoints x,x+h of proportional gradients, h and
w=(a−1)x−h lie on the cubic and the gradient at w is a times that at h. -/
theorem cubicEndpoint_displacement [NeZero (2:k)] [NeZero (3:k)] (hom : F.IsHomogeneous 3)
    {x h : Vec k n} (onX : eval x F = 0) (onZ : eval (x+h) F = 0) {a : k} (nz : a ≠ 0)
    (pair : gradientAt F (x+h) = a • gradientAt F x) :
    eval h F = 0 ∧ eval ((a-1) • x-h) F = 0 ∧
      gradientAt F ((a-1) • x-h) = a • gradientAt F h := by
  let z := x+h
  have w : (a-1) • x-h = a • x-z := by dsimp [z]; rw [sub_smul,one_smul]; abel
  have negH : x-z = -h := by dsimp [z]; abel
  have values := cubicEndpoint_line hom onX onZ nz pair
  refine ⟨?_,?_,?_⟩
  · simpa [z] using values (-1) 1
  · rw [w,sub_eq_add_neg]
    simpa only [neg_one_smul] using values a (-1)
  · have sign : gradientAt F (-h) = gradientAt F h := by simpa using cubicGradient_smul hom (-1:k) h
    have gh := endpointGradientSub hom x z 1
    rw [one_smul,one_pow,one_smul,one_smul,negH,sign,show gradientAt F z = _ from pair] at gh
    rw [w,endpointGradientSub hom,pair,gh]
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring

/-- At equal gradients the midpoint itself is on the cubic and in the Hessian kernel. -/
theorem cubicEndpoint_equalMidpoint [NeZero (2:k)] [NeZero (3:k)] (hom : F.IsHomogeneous 3)
    {x h : Vec k n} (onX : eval x F = 0) (onZ : eval (x+h) F = 0)
    (pair : gradientAt F (x+h) = gradientAt F x) :
    eval (x+(2:k)⁻¹ • h) F = 0 ∧ hessian F h *ᵥ (x+(2:k)⁻¹ • h) = 0 := by
  have two : (2:k)⁻¹+(2:k)⁻¹=1 := by
    field_simp [NeZero.ne (2:k)]
    exact one_add_one_eq_two
  have midpoint : (2:k)⁻¹ • x+(2:k)⁻¹ • (x+h)=x+(2:k)⁻¹ • h := by
    rw [smul_add,←add_assoc,←add_smul,two,one_smul]
  refine ⟨midpoint ▸ cubicEndpoint_line hom onX onZ one_ne_zero
    (by simpa only [one_smul] using pair) _ _,?_⟩
  rw [cubicGradient_add hom,cubicHessian_mul_swap hom] at pair
  rw [mulVec_add,mulVec_smul,cubicHessian_mul_self hom,smul_smul,inv_mul_cancel₀ (NeZero.ne (2:k)),one_smul]
  exact add_left_cancel (a:=gradientAt F x) (by rw [←add_assoc,pair,add_zero])

/-- The proportionality factor ranges over the punctured affine line with 1 removed. -/
def unequalGradientEndpoints (F : Poly k n) (h : Vec k n) : Set (Vec k n) :=
  {x | eval x F = 0 ∧ eval (x+h) F = 0 ∧ ∃ a : k, a ≠ 0 ∧ a ≠ 1 ∧
    gradientAt F (x+h) = a • gradientAt F x}

/-- At a singular displacement the unequal-ratio endpoints use at most
one free affine parameter in addition to a point of the singular cone. -/
theorem unequalGradientEndpoints_singular_dimension [NeZero (2:k)] [NeZero (3:k)]
    (hom : F.IsHomogeneous 3) (h : Vec k n) (sing : gradientAt F h = 0) :
    affineDim (unequalGradientEndpoints F h) ≤ affineDim (singularCone F)+1 := by
  let P (i : Fin n) : Poly k (n+1) :=
    X ((0 : Fin 1).natAdd n) * (X (i.castAdd 1) + C (h i))
  apply (affineDim_mono (T := parametrizedImage (singularCone F) P) ?_).trans
    (parametrizedImage_dimension _ P)
  rintro x ⟨onX,onZ,a,nz,ne,pair⟩
  obtain ⟨_,value,grad⟩ := cubicEndpoint_displacement hom onX onZ nz pair
  rw [sing,smul_zero] at grad
  let w := (a-1) • x-h
  refine ⟨w,⟨value,fun i ↦ congrFun grad i⟩,fun _ ↦ (a-1)⁻¹,?_⟩
  funext i
  simp only [P,map_mul,map_add,eval_X,eval_C,Fin.append_right,Fin.append_left]
  change (a-1)⁻¹ * ((a-1)*x i-h i+h i)=x i
  rw [sub_add_cancel,inv_mul_cancel_left₀ (sub_ne_zero.mpr ne)]

/-- A nonzero gradient coordinate at h reads off the ratio from w alone. -/
theorem cubicEndpoint_recoverRatio [NeZero (2:k)] [NeZero (3:k)] (hom : F.IsHomogeneous 3)
    {x h : Vec k n} (onX : eval x F = 0) (onZ : eval (x+h) F = 0) {a : k} (nz : a ≠ 0)
    (pair : gradientAt F (x+h) = a • gradientAt F x) {j : Fin n} (nonzero : gradientAt F h j ≠ 0) :
    gradientAt F ((a-1) • x-h) j / gradientAt F h j = a := by
  rw [(cubicEndpoint_displacement hom onX onZ nz pair).2.2]
  exact mul_div_cancel_right₀ _ nonzero

end DimensionGrowth
