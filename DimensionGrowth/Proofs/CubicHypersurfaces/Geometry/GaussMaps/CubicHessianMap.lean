/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The Hessian of a cubic is linear in its point. Its associated
trilinear form is symmetric, and its kernel as a matrix-valued map is
the vector vertex. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def cubicHessianMap (F : Poly k n) : Vec k n →ₗ[k] Mat k n :=
  (quadricHessian k n).comp (Fintype.linearCombination k fun i ↦ pderiv i F)

theorem cubicHessianMap_apply {F : Poly k n} (hom : F.IsHomogeneous 3) (x : Vec k n) :
    cubicHessianMap F x = hessian F x := by
  ext i j
  change eval 0 (pderiv j (pderiv i (polar F x))) = eval x (pderiv i (pderiv j F))
  rw [polar_second_derivatives hom,eval_C,pderiv_comm]

theorem hessian_isSymm (F : Poly k n) (x : Vec k n) : (hessian F x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ congrArg (eval x) (pderiv_comm j i F)

/-- The two point arguments in a cubic Hessian contraction can be
interchanged. The component with index i is the polar pairing of ∂ᵢF. -/
theorem cubicHessian_mul_swap {F : Poly k n} (hom : F.IsHomogeneous 3) (x y : Vec k n) :
    (hessian F x) *ᵥ y = (hessian F y) *ᵥ x := by
  funext i
  obtain ⟨A,sym,rows,_⟩ := quadric_gradient (show (pderiv i F).IsHomogeneous 2 from hom.pderiv)
  have value (u v : Vec k n) : ((hessian F u) *ᵥ v) i = v ⬝ᵥ A *ᵥ u := by
    rw [dotProduct_comm v]
    change ∑ j, eval u (pderiv i (pderiv j F)) * v j = ∑ j, (A *ᵥ u) j * v j
    apply Finset.sum_congr rfl
    intro j _
    rw [pderiv_comm i j,rows]
    simp [linForm,Matrix.mulVec,dotProduct]
  rw [value,value,sym.dotProduct_mulVec_comm]

theorem cubicHessian_mul_self {F : Poly k n} (hom : F.IsHomogeneous 3) (x : Vec k n) :
    (hessian F x) *ᵥ x = (2:k) • gradientAt F x := by
  funext i
  have eq := congrArg (eval x) (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,two_nsmul,map_add] at eq
  change ∑ j, eval x (pderiv i (pderiv j F)) * x j = 2 * eval x (pderiv i F)
  rw [two_mul,← eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_comm,mul_comm]

theorem cubicGradient_add [NeZero (2 : k)] {F : Poly k n} (hom : F.IsHomogeneous 3) (x y : Vec k n) :
    gradientAt F (x+y) = gradientAt F x + (hessian F x) *ᵥ y + gradientAt F y := by
  have h := cubicHessian_mul_self hom (x+y)
  rw [← cubicHessianMap_apply hom,map_add,cubicHessianMap_apply hom,cubicHessianMap_apply hom,
    add_mulVec,mulVec_add,mulVec_add,cubicHessian_mul_self hom,cubicHessian_mul_self hom,
    cubicHessian_mul_swap hom y x] at h
  funext i
  have eq := congrFun h i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at eq ⊢
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination -eq

theorem cubicHessian_self_zero_iff [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3) (x : Vec k n) :
    (hessian F x) *ᵥ x = 0 ↔ x ∈ singularCone F := by
  rw [cubicHessian_mul_self hom]
  constructor
  · intro zero
    have grad := (smul_eq_zero.mp zero).resolve_left (by norm_num)
    have entries (i) : eval x (pderiv i F) = 0 := congrFun grad i
    have eq := congrArg (eval x) hom.sum_X_mul_pderiv
    simp only [map_sum,map_mul,entries,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] at eq
    exact ⟨(mul_eq_zero.mp eq.symm).resolve_left (by norm_num),entries⟩
  · intro hx
    rw [show gradientAt F x = 0 from funext hx.2,smul_zero]

theorem cubicHessianMap_ker [Infinite k] [NeZero (2 : k)] {F : Poly k n} (hom : F.IsHomogeneous 3) :
    LinearMap.ker (cubicHessianMap F) = LinearMap.ker (Fintype.linearCombination k fun i ↦ pderiv i F) := by
  ext x
  change quadricHessian k n (polar F x) = 0 ↔ polar F x = 0
  refine ⟨fun zero ↦ ?_,fun eq ↦ eq ▸ map_zero _⟩
  have quadHom : (polar F x).IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    exact (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).C_mul _
  apply MvPolynomial.funext
  intro y
  have diag := (quadricHessian_spec quadHom).2.2 y
  rw [zero] at diag
  simpa only [map_zero] using (mul_eq_zero.mp (show 2*eval y (polar F x) = 0 by
    simpa [quad,dot] using diag.symm)).resolve_left (NeZero.ne (2:k))

end DimensionGrowth
