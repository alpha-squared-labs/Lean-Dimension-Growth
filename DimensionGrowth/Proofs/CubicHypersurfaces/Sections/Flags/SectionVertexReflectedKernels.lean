/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexMixedKernel
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSectionVertexResidue

/-! A line in the Hessian kernel at p, whose translates over p+h lift
modulo a fixed subspace A, is a vertex of the marked cubic section.
The opposite translates p+h and p-h cancel the correction in A. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] {n : ℕ}

theorem sectionVertex_of_reflectedKernels {F : Poly k n} (hom : F.IsHomogeneous 3)
    (H A : Submodule k (Vec k n)) (p w : Vec k n) (hw : w∈H) (pw : hessian F p *ᵥ w=0)
    (separates : ∀ a∈A,(∀ v∈H,v ⬝ᵥ hessian F p *ᵥ a=0) → a=0)
    (silent : ∀ h∈H,∀ a∈A,∀ v∈H,v ⬝ᵥ hessian F h *ᵥ a=0)
    (lifts : ∀ h∈H,∃ a∈A,hessian F (p+h) *ᵥ (w+a)=0) : w∈sectionVertexSpace F H := by
  refine ⟨hw,fun h hh ↦ ?_⟩
  obtain ⟨a,ha,plus⟩ := lifts h hh
  obtain ⟨b,hb,minus⟩ := lifts (-h) (H.neg_mem hh)
  let M := hessian F p
  let N := hessian F h
  have pos : hessian F (p+h)=M+N := by simp only [M,N,←cubicHessianMap_apply hom,map_add]
  have neg : hessian F (p+-h)=M+-N := by simp only [M,N,←cubicHessianMap_apply hom,map_add,map_neg]
  have mw : M *ᵥ w=0 := pw
  rw [pos,add_mulVec,mulVec_add,mw,zero_add,mulVec_add] at plus
  rw [neg,add_mulVec,neg_mulVec,mulVec_add,mw,zero_add,mulVec_add] at minus
  have plusH (v) (hv : v∈H) : v ⬝ᵥ M *ᵥ a+v ⬝ᵥ N *ᵥ w=0 := by
    have raw := congrArg (v ⬝ᵥ ·) plus
    simpa only [dotProduct_add,dotProduct_zero,silent h hh a ha v hv,add_zero,N] using raw
  have minusH (v) (hv : v∈H) : v ⬝ᵥ M *ᵥ b-v ⬝ᵥ N *ᵥ w=0 := by
    have raw := congrArg (v ⬝ᵥ ·) minus
    simpa only [dotProduct_add,dotProduct_neg,dotProduct_zero,N,silent h hh b hb v hv,add_zero,sub_eq_add_neg] using raw
  have ab : a+b=0 := by
    apply separates (a+b) (A.add_mem ha hb)
    intro v hv
    rw [mulVec_add,dotProduct_add]
    change v ⬝ᵥ M *ᵥ a+v ⬝ᵥ M *ᵥ b=0
    linear_combination plusH v hv+minusH v hv
  have bm : b=-a := eq_neg_of_add_eq_zero_left (add_comm b a ▸ ab)
  rw [bm,mulVec_neg,mulVec_neg] at minus
  have killed : N *ᵥ a=0 := by
    funext i
    have e := congrFun plus i
    have f := congrFun minus i
    simp only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply] at e f ⊢
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination e+f
  have orth : h ⬝ᵥ M *ᵥ a=0 := by
    change h ⬝ᵥ hessian F p *ᵥ a=0
    rw [cubicHessian_triple_swap hom,show hessian F h *ᵥ a=0 from killed,dotProduct_zero]
  have twice := plusH h hh
  rw [orth,zero_add,show N=hessian F h from rfl,(hessian_isSymm F h).dotProduct_mulVec_comm,cubicHessian_mul_self hom,
    dotProduct_smul,smul_eq_mul] at twice
  exact (eval_polar_eq_dot_gradient ..).trans ((mul_eq_zero.mp twice).resolve_left (NeZero.ne (2:k)))

end DimensionGrowth
