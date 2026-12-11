/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
public import DimensionGrowth.Statements.FiniteModels
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The opposite scalar term for a cubic, with its original frequency.
Translation to the midpoint leaves a homogeneous quadratic and a
constant depending only on the displacement. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ} [NeZero (2:k)] [NeZero (3:k)]

private theorem cubicResidue_addPolars {F : Poly k n} (hom : F.IsHomogeneous 3) (x y : Vec k n) :
    eval (x+y) F = eval x F + eval y F + eval x (polar F y) + eval y (polar F x) := by
  have euler (v : Vec k n) : v ⬝ᵥ gradientAt F v=3*eval v F := by
    simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
      using congrArg (eval v) hom.sum_X_mul_pderiv
  have xx : x ⬝ᵥ (hessian F x) *ᵥ y=2*(y ⬝ᵥ gradientAt F x) := by
    rw [(hessian_isSymm ..).dotProduct_mulVec_comm,cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul]
  have yy : y ⬝ᵥ (hessian F x) *ᵥ y=2*(x ⬝ᵥ gradientAt F y) := by
    rw [cubicHessian_mul_swap hom,(hessian_isSymm ..).dotProduct_mulVec_comm,cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul]
  have sum := euler (x+y)
  rw [cubicGradient_add hom,add_dotProduct] at sum
  simp only [dotProduct_add,euler,xx,yy] at sum
  simp only [eval_polar_eq_dot_gradient]
  change _ = _ + _ + y ⬝ᵥ gradientAt F x + x ⬝ᵥ gradientAt F y
  apply mul_left_cancel₀ (NeZero.ne (3:k))
  linear_combination -sum

theorem oppositeCubic_midpoint {F : Poly k n} (hom : F.IsHomogeneous 3) (h x : Vec k n) :
    eval (x+(2:k)⁻¹ • h) F - eval (x-(2:k)⁻¹ • h) F = (2:k)⁻¹*quad (hessian F h) x+eval h F/4 := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have scale (a : k) : polar F (a • h)=a • polar F h := D.map_smul a h
  have add (a : k) : eval (x+a • h) F=eval x F+a^3*eval h F+a*eval x (polar F h)+a^2*eval h (polar F x) := by
    rw [cubicResidue_addPolars hom,hom.eval_smul,scale,smul_eq_C_mul,map_mul,eval_C,(cubicPolar_homogeneous hom x).eval_smul]
  have hq : quad (hessian F h) x=2*eval x (polar F h) := by
    rw [←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom h)).2.2 x
  rw [sub_eq_add_neg (a:=x),←neg_smul,add,add,hq]
  have two := NeZero.ne (2:k)
  rw [show (4:k)=2*2 by ring]
  field_simp [two]
  ring

/-- The centered transform with the two scalar denominators used by
the original correlation. -/
@[expose] def oppositeQuadraticPiece [Fintype k] (ψ : AddChar k ℂ) (A : Mat k n) (a : k) (v : Vec k n) : ℂ := by
  classical
  exact (Fintype.card k:ℂ)⁻¹^2 * ∑ r : k, if r=0 then 0 else
    phaseSum ψ Set.univ (fun x ↦ r*(quad A x+a)+dot v x)

theorem scalarPiece_opposite_midpoint [Fintype k] (ψ : AddChar k ℂ) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (h l : Vec k n) : scalarPiece ψ F Set.univ (fun _ _ b r ↦ r≠0 ∧ b=-r) h l =
      ψ (-dot l ((2:k)⁻¹ • h)) * oppositeQuadraticPiece ψ ((2:k)⁻¹ • hessian F h) (eval h F/4) l := by
  classical
  let w := (2:k)⁻¹ • h
  have double : w+w=h := by rw [show w+w=((2:k)⁻¹+(2:k)⁻¹) • h from (add_smul ..).symm]; field_simp [NeZero.ne (2:k)]; simp
  have center (x : Vec k n) : x-w+h=x+w := by rw [←double]; abel
  let A := (2:k)⁻¹ • hessian F h
  have form (x) : quad A x=(2:k)⁻¹*quad (hessian F h) x := by
    change x ⬝ᵥ ((2:k)⁻¹ • hessian F h) *ᵥ x=_
    rw [smul_mulVec,dotProduct_smul]; rfl
  have mask (r : k) :
      phaseSum ψ Set.univ (fun x ↦ (-r)*eval x F+r*eval (x+h) F+dot l x) =
      ψ (-dot l w)*phaseSum ψ Set.univ (fun x ↦ r*(quad A x+eval h F/4)+dot l x) := by
    unfold phaseSum
    simp only [Set.mem_univ,ite_true]
    rw [←(Equiv.subRight w).sum_comp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [←AddChar.map_add_eq_mul]
    apply congrArg ψ
    change (-r)*eval (x-w) F+r*eval (x-w+h) F+l ⬝ᵥ (x-w)=_
    rw [center,dotProduct_sub,form]
    change _ = -(l ⬝ᵥ w) + (r*((2:k)⁻¹*quad (hessian F h) x+eval h F/4)+l ⬝ᵥ x)
    linear_combination r*oppositeCubic_midpoint hom h x
  have scalarMask (r b : k) :
      phaseSum ψ {x | appendMask (Set.univ : Set (Vec k n)) h x ∧ (r≠0 ∧ b=-r)}
        (fun x ↦ b*eval x F+r*eval (x+h) F+dot l x) = if r≠0 ∧ b=-r then
        phaseSum ψ Set.univ (fun x ↦ b*eval x F+r*eval (x+h) F+dot l x) else 0 := by
    by_cases test : r≠0 ∧ b=-r <;> simp [phaseSum,appendMask,test]
  unfold scalarPiece oppositeQuadraticPiece
  rw [Finset.sum_comm,mul_left_comm]
  apply congrArg (fun z : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [scalarMask]
  by_cases nr : r=0
  · simp [nr]
  simp only [and_iff_right nr,Finset.sum_ite_eq',Finset.mem_univ,ite_true,ite_eq_right nr]
  exact mask r

end DimensionGrowth
