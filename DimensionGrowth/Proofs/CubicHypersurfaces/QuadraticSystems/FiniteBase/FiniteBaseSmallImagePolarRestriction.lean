/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImagePolarRanks
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks

/-! Restrictions of the original quadrics to a rank-one Jacobian kernel.
In the finite-base branch one always retains two independent restrictions.
At a nonzero output, adjoining the radial value spans all outputs. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] {f : ℕ}

private theorem restrictedValue (M : NormalForms k 4 f) (W : Submodule k (Vec k 4))
    {x : Vec k 4} (mem : x∈W) : M.mapValue x∈ outputDirections M.mapValue W :=
  Submodule.subset_span ⟨x,mem,0,W.zero_mem,by rw [M.quadraticValue_origin,sub_zero]⟩

/-- On each vector subspace of the four normals, the dimension of the
space of output differences is at least the dimension of the subspace minus one. -/
theorem finiteBase_restrictionRank [IsAlgClosed k] (M : NormalForms k 4 f) (finite : M.base.Finite)
    (W : Submodule k (Vec k 4)) : finrank k W≤finrank k (outputDirections M.mapValue W)+1 := by
  let U := outputDirections M.mapValue W
  have fibres (y : Vec k f) : dimAtMost {x | x∈W ∧ ∀ i,eval x (M.outputs i)=y i} 1 := by
    exact dimAtMost_subset (fun x hx ↦ show M.mapValue x=y from funext hx.2) (normalForms_finiteBase_fibers M finite y)
  have le := constructible_fibre_dimension (W:Set _) ⟨_,quadricZeroCentre_linearSpace_complexity W⟩ M.outputs fibres
  have image : M.mapValue '' (W:Set _) ⊆ U := by
    rintro _ ⟨x,h,rfl⟩
    exact M.restrictedValue W h
  have cap := le.trans (add_le_add_left (affineDim_mono image) (1:WithBot ℕ∞))
  rw [subspace_affineDim,subspace_affineDim] at cap
  exact_mod_cast cap

/-- For nonzero H(p) and a rank-one differential, the values on the
three-dimensional kernel, together with H(p), span all original outputs. -/
theorem nonzeroValue_restrictionRank [NeZero (2:k)] (M : NormalForms k 4 f)
    (p : Vec k 4) (nonzero : M.mapValue p≠0) (low : (jacobian M.outputs p).rank≤1) :
    f≤finrank k (outputDirections M.mapValue (jacobian M.outputs p).mulVecLin.ker)+1 := by
  let J := (jacobian M.outputs p).mulVecLin
  let W := J.ker
  let U := outputDirections M.mapValue W
  have radial : J p=(2:k) • M.mapValue p := by
    funext i
    change (jacobian M.outputs p).row i ⬝ᵥ p=2*M.mapValue p i
    rw [M.jacobian_quadric_row,dotProduct_comm]
    exact (quadricHessian_spec (M.quadratic i)).2.2 p
  have active : J p≠0 := radial ▸ smul_ne_zero (NeZero.ne _) nonzero
  have range : k ∙ J p=J.range := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (LinearMap.mem_range_self J p))
    (by rw [finrank_span_singleton active,show finrank k J.range=(jacobian M.outputs p).rank from finrank_range_mulVecLin _];exact low)
  let V := k ∙ M.mapValue p
  have span : ⊤≤U⊔V := by
    rw [←normalQuadrics_spanValues M]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (range.symm ▸ LinearMap.mem_range_self J x)
    let w := x-s • p
    have ker : J w=0 := by rw [show w=x-s • p from rfl,map_sub,map_smul,hs,sub_self]
    have val : M.mapValue x=M.mapValue w+s^2 • M.mapValue p := by
      conv_lhs => rw [show x=w+s • p from (sub_add_cancel ..).symm]
      funext i
      change eval (w+s • p) (M.outputs i)=M.mapValue w i+s^2*M.mapValue p i
      rw [quadric_normalIncrement (M.quadratic i),mulVec_smul,smul_dotProduct,(M.quadratic i).eval_smul]
      have cross : (quadricHessian k 4 (M.outputs i) *ᵥ p) ⬝ᵥ w=0 := by
        rw [←M.jacobian_quadric_row]; exact congrFun ker i
      rw [cross,smul_zero,add_zero]
      rfl
    rw [val]
    exact Submodule.add_mem_sup (M.restrictedValue W ker) (Submodule.mem_span_singleton.mpr ⟨s^2,rfl⟩)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [top_le_iff.mp span,finrank_top,finrank_fin_fun,
    show finrank k V=1 from finrank_span_singleton nonzero] at dim
  change f≤finrank k U+1
  omega

end DimensionGrowth.NormalForms
