/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootFlag
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import Mathlib.Algebra.MvPolynomial.Funext

/-! The first polar at a point of the root radical in the regular quotient count in eight
effective variables. Both the coefficient of the normal square and the residual linear form are
given in the original coordinates. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
namespace PencilRootCoordinates

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {S : Submodule k (Vec k n)}
    (P : PencilRootCoordinates S) {F : Poly k n}

def squareCoefficient (F : Poly k n) : Vec k n →ₗ[k] k :=
  dotProductEquiv k _ (gradientAt F P.v)

def residualNormal (F : Poly k n) (u : Vec k n) : Vec k n :=
  P.w ᵥ* hessian F u - eval P.w (polar F u) • P.a

omit [CharZero k] in
private theorem squareCoefficient_value (u : Vec k n) :
    P.squareCoefficient F u=eval P.v (polar F u) := by
  rw [eval_polar_eq_dot_gradient]
  exact dotProduct_comm (gradientAt F P.v) u

omit [CharZero k] in
theorem residualNormal_pair {u x : Vec k n} :
    P.residualNormal F u ⬝ᵥ x =
      P.w ⬝ᵥ hessian F u *ᵥ x-eval P.w (polar F u)*(P.a ⬝ᵥ x) := by
  rw [residualNormal,sub_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_mulVec]

private theorem polar_expand (hom : F.IsHomogeneous 3) (u z x : Vec k n) (d : k) :
    eval (d • z+x) (polar F u)=d^2*eval z (polar F u)+d*(z ⬝ᵥ hessian F u *ᵥ x)+eval x (polar F u) := by
  have diag (y : Vec k n) : quad (hessian F u) y=2*eval y (polar F u) := by
    rw [←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom u)).2.2 y
  have eq := Pencil.quad_expand (hessian F u) (hessian_isSymm F u) z x d
  rw [diag,diag,diag] at eq
  change _=d^2*(2*eval z (polar F u))+2*d*(z ⬝ᵥ hessian F u *ᵥ x)+2*eval x (polar F u) at eq
  linear_combination eq/2

/-- On the distinguished hyperplane the polar of every element of the
first radical is a scalar times the square of the other normal. -/
theorem rootPolar_on_hyperplane (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0)
    {u : Vec k n} (hu : u∈P.firstRadical F) (x : Vec k n) (hx : P.a ⬝ᵥ x=0) :
    eval x (polar F u)=P.squareCoefficient F u*(P.t ⬝ᵥ x)^2 := by
  let d := P.t ⬝ᵥ x
  let z := x-d • P.v
  have zs : z∈S := by simpa only [hx,zero_smul,sub_zero] using P.eraseNormals x
  have vz : P.v ⬝ᵥ hessian F u *ᵥ z=0 := by
    rw [cubicHessian_mul_swap hom u z,P.rootMixed hom van hu zs,dotProduct_smul,
      dotProduct_comm P.v P.a,P.normalValues.1,smul_zero]
  have vanQ : eval z (polar F u)=0 := polar_vanishes_on_subspace van hu.1 z zs
  have eq := polar_expand hom u P.v z d
  rw [show d • P.v+z=x by dsimp [z]; abel,vz,vanQ,mul_zero,add_zero,add_zero] at eq
  rw [eq,P.squareCoefficient_value,mul_comm]

/-- The identity for the two cubic polars, with the two polynomials and the linear
coefficient defined over the field of the original cubic. -/
theorem rootPolar_identity (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0)
    {u : Vec k n} (hu : u∈P.firstRadical F) :
    polar F u=linForm P.a*linForm (P.residualNormal F u)+C (P.squareCoefficient F u)*(linForm P.t)^2 := by
  apply MvPolynomial.funext
  intro x
  let d := P.a ⬝ᵥ x
  let z := x-d • P.w
  have hz : P.a ⬝ᵥ z=0 := by
    simp only [z,d,dotProduct_sub,dotProduct_smul,P.normalValues.2.2.1,smul_eq_mul,mul_one,sub_self]
  have tz : P.t ⬝ᵥ z=P.t ⬝ᵥ x := by
    simp only [z,dotProduct_sub,dotProduct_smul,P.normalValues.2.2.2,smul_zero,sub_zero]
  have diag : P.w ⬝ᵥ hessian F u *ᵥ P.w=2*eval P.w (polar F u) := by
    rw [←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom u)).2.2 P.w
  have wz : P.w ⬝ᵥ hessian F u *ᵥ z=P.w ⬝ᵥ hessian F u *ᵥ x-d*(2*eval P.w (polar F u)) := by
    simp only [z,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,diag]
  have eq := polar_expand hom u P.w z d
  rw [show d • P.w+z=x by dsimp [z]; abel,wz,P.rootPolar_on_hyperplane hom van hu z hz,tz] at eq
  have form (l : Vec k n) : eval x (linForm l)=l ⬝ᵥ x := by simp [linForm,dotProduct]
  rw [map_add,map_mul,map_mul,map_pow,eval_C,form,form,form,P.residualNormal_pair,eq]
  dsimp only [d]
  ring

/-- The residual form detects precisely the common radical on R. -/
theorem residualNormal_vanish_iff (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0)
    {u : Vec k n} (hu : u∈P.firstRadical F) :
    (∀ x∈S, P.residualNormal F u ⬝ᵥ x=0) ↔ u∈pencilTangentRadical F S := by
  rw [P.commonRadical_on_root hom van hu]
  refine forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
  rw [P.residualNormal_pair,((P.mem_tangent x).mp hx).1,mul_zero,sub_zero,
    show P.w ⬝ᵥ hessian F u *ᵥ x=x ⬝ᵥ hessian F u *ᵥ P.w from (hessian_isSymm F u).dotProduct_mulVec_comm,
    cubicHessian_mul_swap hom u P.w]

end PencilRootCoordinates
end DimensionGrowth
