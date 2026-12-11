/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements

/-! A vertex translates the gradient of a cubic trivially. Its normal
coordinate therefore translates a finite fibre of the quadratic map
into itself. Over an infinite field this forces the coordinate to vanish. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.NormalForms

/-- A generically finite quadratic map with independent coordinates yields
a cubic using every variable of a full normal presentation. -/
theorem genericallyFinite_effective {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {f t : ℕ}
    {F : Poly k (f+t)} (M : NormalForms k t f) (model : M.hasModel F)
    (gen : M.genericallyFinite) (hom : F.IsHomogeneous 3) : effective F=f+t := by
  obtain ⟨L,onto,values⟩ := model
  have rank : finrank k (Vec k (f+t))=finrank k (Vec k f × Vec k t) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto,onto⟩
  obtain ⟨g,⟨t₀,good⟩,finite⟩ := gen
  have vertexEq : vertex F={0} := by
    apply M.vertex_eq_zero_of_normal L onto values e.injective
    intro v hv
    have ker : v∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hv
    have matrix : hessian F v=0 := (cubicHessianMap_apply hom v).symm.trans ker
    have h := cubicHessian_mul_self hom v
    rw [matrix,zero_mulVec] at h
    have zero : gradientAt F v=0 := (smul_eq_zero.mp h.symm).resolve_left (NeZero.ne (2:k))
    let x := e.symm (0,t₀)
    have translated (s : k) : gradientAt F (x+s • v)=gradientAt F x := by
      rw [cubicGradient_add hom,cubicGradient_smul hom,zero,mulVec_smul,cubicHessian_mul_swap hom x v,
        matrix,zero_mulVec,smul_zero,smul_zero,add_zero,add_zero]
    let line (s : k) := t₀+s • (e v).2
    have inside : line '' Set.univ ⊆ M.fiber (M.mapValue t₀) := by
      rintro _ ⟨s,_,rfl⟩
      change M.mapValue (t₀+s • (e v).2)=M.mapValue t₀
      have eq := (M.splitGradient_eq e values _ _ (translated s)).1
      simpa only [x,map_add,map_smul,e.apply_symm_apply,Prod.snd_add,
        show (s • e v).2=s • (e v).2 from (LinearMap.snd k (Vec k f) (Vec k t)).map_smul s (e v)] using eq
    by_contra nz
    have inj : Function.Injective line := fun s u eq ↦ smul_left_injective k nz (add_left_cancel eq)
    exact Set.infinite_univ (Set.Finite.of_finite_image ((finite _ good).subset inside) inj.injOn)
  obtain ⟨same,total⟩ := vertex_kernel_rank F
  have trivial : (Fintype.linearCombination k (fun i ↦ pderiv i F)).ker=⊥ :=
    SetLike.coe_injective (same.symm.trans vertexEq)
  rwa [trivial,finrank_bot,add_zero] at total

end DimensionGrowth.NormalForms
