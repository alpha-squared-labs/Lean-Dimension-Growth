/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySectionRadical
import Mathlib.Algebra.MvPolynomial.Funext

/-! A section Hessian of rank three can be chosen while retaining a
nonzero mixed polar of a prescribed radical direction. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n : ℕ}

theorem oneBinaryOutput_activeSectionRadical {F : Poly k n} (hom : F.IsHomogeneous 3)
    {E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H) (dim : finrank k E+3=finrank k H)
    (a : Vec k n) (active : ∃ x∈H,hessian F x *ᵥ a≠0) :
    ∃ h∈H,restrictedMatrixRadical (hessian F h) H=E ∧ hessian F h *ᵥ a≠0 := by
  obtain ⟨h,v,det⟩ := oneBinaryOutput_sectionHessianTriple hom binary
  by_cases live : hessian F h.val *ᵥ a≠0
  · exact ⟨h.val,h.property,oneBinaryOutput_sectionRadical_of_triple hom binary dim h v det,live⟩
  obtain ⟨x,xh,nx⟩ := active
  let gram (z : Vec k n) := Matrix.of fun i j ↦ (v i).val ⬝ᵥ hessian F z *ᵥ (v j).val
  let D : Mat (Poly k 1) 3 := Matrix.of fun i j ↦ C (gram h.val i j)+X 0*C (gram x i j)
  have affine (u : k) : hessian F (h.val+u • x)=hessian F h.val+u • hessian F x := by
    simp only [←cubicHessianMap_apply hom,map_add,map_smul]
  have atD (z : Vec k 1) : (eval z).mapMatrix D=gram (h.val+z 0 • x) := by
    ext i j
    change eval z (C (gram h.val i j)+X 0*C (gram x i j))=(v i).val ⬝ᵥ hessian F (h.val+z 0 • x) *ᵥ (v j).val
    rw [map_add,map_mul,eval_C,eval_C,eval_X,affine,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul]
    rfl
  have nz : D.det≠0 := by
    intro eq
    have val := congrArg (eval (0:Vec k 1)) eq
    rw [RingHom.map_det,atD,Pi.zero_apply,zero_smul,add_zero,map_zero] at val
    exact det val
  obtain ⟨z,hit⟩ : ∃ z : Vec k 1,eval z (X 0*D.det)≠0 := by
    by_contra! never
    exact mul_ne_zero (X_ne_zero 0) nz (MvPolynomial.funext fun z ↦ (never z).trans (map_zero _).symm)
  rw [map_mul,eval_X,RingHom.map_det,atD] at hit
  let h' : H := ⟨h.val+z 0 • x,H.add_mem h.property (H.smul_mem _ xh)⟩
  refine ⟨h'.val,h'.property,oneBinaryOutput_sectionRadical_of_triple hom binary dim h' v (right_ne_zero_of_mul hit),?_⟩
  change hessian F (h.val+z 0 • x) *ᵥ a≠0
  rw [affine,add_mulVec,smul_mulVec,not_ne_iff.mp live,zero_add]
  exact smul_ne_zero (left_ne_zero_of_mul hit) nx

end DimensionGrowth
