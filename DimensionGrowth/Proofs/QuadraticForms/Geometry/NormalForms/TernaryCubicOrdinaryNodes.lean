/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! If a ternary cubic has one ordinary double point, every nonzero
singular direction also has a Hessian of rank two. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem rankOne_killsIsotropic {n : ℕ} (M : Mat k n) (sym : M.IsSymm) (low : M.rank≤1)
    (v : Vec k n) (iso : v ⬝ᵥ M *ᵥ v=0) : M *ᵥ v=0 := by
  by_contra live
  have subset : k ∙ (M *ᵥ v)≤M.mulVecLin.range :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (M.mulVecLin.mem_range_self v)
  have eq : k ∙ (M *ᵥ v)=M.mulVecLin.range := Submodule.eq_of_le_of_finrank_le subset (by
    rw [finrank_span_singleton live,finrank_range_mulVecLin];exact low)
  apply live
  funext i
  let z : Vec k n := Pi.single i 1
  have member : M *ᵥ z∈k ∙ (M *ᵥ v) := eq ▸ M.mulVecLin.mem_range_self z
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp member
  have kill : z ⬝ᵥ M *ᵥ v=0 := by
    rw [sym.dotProduct_mulVec_comm,←hc,dotProduct_smul,iso,smul_zero]
  simpa [z] using kill

private theorem selfKernel_dimension (M : Mat k 3) (v : Vec k 3) (nz : v≠0) (kill : M *ᵥ v=0) :
    M.rank≤2 ∧ (M.rank=2 → M.mulVecLin.ker=k ∙ v) := by
  have sub : k ∙ v≤M.mulVecLin.ker := (Submodule.span_singleton_le_iff_mem ..).mpr kill
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dim
  change M.rank+finrank k M.mulVecLin.ker=3 at dim
  have size := Submodule.finrank_mono sub
  rw [finrank_span_singleton nz] at size
  have arith (r s : ℕ) (h : r+s=3) (hs : 1≤s) : r≤2 ∧ (r=2 → s≤1) := by omega
  have bounds := arith _ _ dim size
  exact ⟨bounds.1,fun rank ↦ (Submodule.eq_of_le_of_finrank_le sub ((bounds.2 rank).trans_eq (finrank_span_singleton nz).symm)).symm⟩

theorem ternaryCubic_singularDirection_hessianRank {D : Poly k 3} (hom : D.IsHomogeneous 3)
    (v : Vec k 3) (vSing : hessian D v *ᵥ v=0) (node : (hessian D v).rank=2)
    (w : Vec k 3) (nw : w≠0) (wSing : hessian D w *ᵥ w=0) : (hessian D w).rank=2 := by
  have nv : v≠0 := by rintro rfl; rw [←cubicHessianMap_apply hom,map_zero,rank_zero] at node;omega
  have hi := (selfKernel_dimension _ _ nw wSing).1
  by_contra other
  have iso : v ⬝ᵥ hessian D w *ᵥ v=0 := by rw [cubicHessian_triple_swap hom w v v,vSing,dotProduct_zero]
  have kill := rankOne_killsIsotropic _ (hessian_isSymm D w) (by omega) v iso
  rw [cubicHessian_mul_swap hom w v] at kill
  have mem : w∈k ∙ v := (selfKernel_dimension _ _ nv vSing).2 node ▸ (show w∈(hessian D v).mulVecLin.ker from kill)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  have nc : c≠0 := fun eq ↦ nw (hc.symm.trans (by rw [eq,zero_smul]))
  apply other
  rw [←hc,←cubicHessianMap_apply hom,map_smul,cubicHessianMap_apply hom,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nc),node]

private theorem hessianSelf_zero_of_doublePolar {D : Poly k 3} (hom : D.IsHomogeneous 3)
    (v : Vec k 3) (flat : polar (polar D v) v=0) : hessian D v *ᵥ v=0 := by
  funext i
  let z : Vec k 3 := Pi.single i 1
  have eq := secondPolarValue hom z v v
  rw [flat,map_zero,cubicHessian_triple_swap hom z v v] at eq
  simpa [z] using eq.symm

theorem ternaryCubic_groundNode_of_doublePolar [NeZero (2:Alg k)] {D : Poly k 3} (hom : D.IsHomogeneous 3)
    (node : ∃ v : Vec (Alg k) 3,hessian (geometric D) v *ᵥ v=0 ∧ (hessian (geometric D) v).rank=2)
    (w : Vec k 3) (nw : w≠0) (flat : polar (polar D w) w=0) : effective (polar D w)=2 := by
  let ι := algebraMap k (Alg k)
  let w' := extendVec ι w
  have nz : w'≠0 := by
    intro h; apply nw;funext i
    exact ι.injective ((congrFun h i).trans (map_zero ι).symm)
  have pg : geometric (polar D w)=polar (geometric D) w' := MovingEightPair.polar_map D w
  have fg : polar (polar (geometric D) w') w'=0 := by
    rw [←pg,←MovingEightPair.polar_map,flat]
    exact map_zero _
  obtain ⟨v,sv,rank⟩ := node
  have rk := ternaryCubic_singularDirection_hessianRank (hom.map ι) v sv rank w' nz
    (hessianSelf_zero_of_doublePolar (hom.map ι) w' fg)
  rw [←effective_baseChange (E:=Alg k) (polar D w)]
  change effective (geometric (polar D w))=2
  have gh : (geometric D).IsHomogeneous 3 := hom.map ι
  rw [pg,←quadricHessian_rank_effective (cubicPolar_homogeneous gh w')]
  change (cubicHessianMap (geometric D) w').rank=2
  rwa [cubicHessianMap_apply gh]

end DimensionGrowth
