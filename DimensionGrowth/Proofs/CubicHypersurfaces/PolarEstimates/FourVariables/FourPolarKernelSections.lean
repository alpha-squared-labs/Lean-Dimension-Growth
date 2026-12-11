/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularSpaces
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase

/-! Proper cubic cuts on the Hessian kernel of an original displacement
in the characteristic of the geometric residue field. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] {n b : ℕ} {F : Poly k n}

/-- At an isotropic displacement, translating a vector in the Hessian
kernel by any multiple of that displacement preserves its cubic value. -/
theorem cubicHessianKernel_translate (hom : F.IsHomogeneous 3) {h u : Vec k n}
    (on : eval h F=0) (kernel : hessian F h *ᵥ u=0) (s : k) :
    eval (u+s • h) F=eval u F := by
  have orth (x y : Vec k n) (dead : hessian F x *ᵥ y=0) : y ⬝ᵥ gradientAt F x=0 := by
    have eq := (hessian_isSymm F x).dotProduct_mulVec_comm (x:=y) (y:=x)
    rw [cubicHessian_mul_self hom,dead,dotProduct_zero,dotProduct_smul,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (NeZero.ne (2:k))
  have uh := orth h u kernel
  have hu := orth u h ((cubicHessian_mul_swap hom u h).trans kernel)
  rw [cubicResidue_addPolars hom,hom.eval_smul,on,eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient]
  change eval u F+s^3*0+(s • h) ⬝ᵥ gradientAt F u+u ⬝ᵥ gradientAt F (s • h)=eval u F
  rw [cubicGradient_smul hom,smul_dotProduct,dotProduct_smul,uh,hu,smul_zero,smul_zero,mul_zero,add_zero,add_zero,add_zero]

/-- In ambient width b+6 with singular dimension at most b+1, the
rank-two kernel cannot be contained in the cubic. At a smooth zero of
rank three, containment of the kernel would extend to a forbidden space
of the same codimension by adjoining the displacement. -/
theorem fourPolar_hessianKernelCuts [IsAlgClosed k] (hom : F.IsHomogeneous 3)
    (ambient : n=b+6) (size : dimAtMost (singularCone F) (b+1:ℕ)) (h : Vec k n)
    (rank : 2≤(hessian F h).rank) :
    let K := (hessian F h).mulVecLin.ker
    dimAtMost {x ∈ K | eval x F=0} (b+3:ℕ) ∧
      (eval h F=0 → gradientAt F h≠0 → 3≤(hessian F h).rank →
        dimAtMost {x ∈ K | eval x F=0} (b+2:ℕ)) := by
  intro K
  have noSpace (U : Submodule k (Vec k n)) (dim : finrank k U=b+4) :
      ∃ x∈U, eval x F≠0 := by
    by_contra! contains
    have lower := codimTwoSpace_singularDimension (e:=b+2) hom (by omega) U (by omega) contains
    have impossible : b+2 ≤ b+1 := by exact_mod_cast lower.trans (affineDim_le_of_dimAtMost size)
    omega
  have dims := (hessian F h).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,Matrix.finrank_range_mulVecLin] at dims
  change (hessian F h).rank+finrank k K=n at dims
  have twoBound : finrank k K≤(b+3)+1 := by omega
  refine ⟨subspaceCut_dimension (d:=b+3) K F twoBound (fun dim ↦ noSpace K dim),?_⟩
  intro on smooth three
  have threeBound : finrank k K≤(b+2)+1 := by omega
  apply subspaceCut_dimension (d:=b+2) K F threeBound
  intro dim
  have outside : h∉K := by
    intro mem
    have dead : hessian F h *ᵥ h=0 := mem
    rw [cubicHessian_mul_self hom] at dead
    exact smooth ((smul_eq_zero.mp dead).resolve_left (NeZero.ne (2:k)))
  have width : finrank k (K ⊔ k ∙ h : Submodule k (Vec k n))=b+4 := by
    rw [Submodule.finrank_sup_span_singleton outside,dim]
  obtain ⟨z,hz,nz⟩ := noSpace _ width
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨u,hu,fun zero ↦ nz ((cubicHessianKernel_translate hom on hu s).trans zero)⟩

end DimensionGrowth
