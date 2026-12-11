/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneSingularHessians
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The rank-one displacement estimate of the polar pencil estimates in singular codimension four.
Away from the singular cone a finite spanning set detects the image line of each rank-one Hessian.
The original vertex can have arbitrary dimension. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private def hessianImageIn (F : Poly k n) (U : Submodule k (Vec k n)) :
    Submodule k (Vec k n) where
  carrier := {x | ∀ v, cubicHessianMap F x *ᵥ v ∈ U}
  zero_mem' := by simp
  add_mem' hx hy v := by rw [map_add,add_mulVec]; exact U.add_mem (hx v) (hy v)
  smul_mem' a x hx v := by rw [map_smul,smul_mulVec]; exact U.smul_mem a (hx v)

/-- In a fixed image line the family of symmetric Hessians has at most
one independent member after quotienting by the vertex. -/
private theorem hessianImageIn_finrank [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (U : Submodule k (Vec k n)) (line : finrank k U ≤ 1) :
    finrank k (hessianImageIn F U) ≤ n-effective F+1 := by
  have vertex : finrank k (cubicHessianMap F).ker = n-effective F := by
    rw [cubicHessianMap_ker hom]
    have h : effective F + finrank k (Fintype.linearCombination k fun i ↦ pderiv i F).ker = n :=
      (vertex_kernel_rank F).2
    exact (Nat.add_sub_cancel_left ..).symm.trans (congrArg (fun t : ℕ ↦ t-effective F) h)
  by_contra! large
  obtain ⟨x,hx,minor⟩ := symmetricFamily_nonzeroMinor_of_dimension (cubicHessianMap F)
    (fun x ↦ (cubicHessianMap_apply hom x) ▸ hessian_isSymm F x) (hessianImageIn F U) (by omega)
  apply minor (twoRowMinorsZero_of_rank ?_)
  rw [← Matrix.finrank_range_mulVecLin]
  exact (Submodule.finrank_mono (show (cubicHessianMap F x).mulVecLin.range ≤ U from
    fun _ ⟨v,eq⟩ ↦ eq ▸ hx v)).trans line

/-- The smooth displacements of Hessian rank one have dimension at
most the vertex dimension plus one. -/
theorem nonsingularRankOneHessian_dimension [IsAlgClosed k] [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) :
    dimAtMost {x | x ∉ singularCone F ∧ (hessian F x).rank ≤ 1} (n-effective F+1 : ℕ) := by
  let S := {x | x ∉ singularCone F ∧ (hessian F x).rank ≤ 1}
  obtain ⟨z,member,spans,_⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  let U i := (hessian F (z i)).mulVecLin.range
  let W i := hessianImageIn F (U i)
  have dims i : dimAtMost (W i : Set (Vec k n)) (n-effective F+1 : ℕ) := by
    refine Or.inr ⟨_,subspace_affineDim (W i),?_⟩
    have line : finrank k (U i) ≤ 1 := by
      rw [show U i = _ from rfl, Matrix.finrank_range_mulVecLin]
      exact (member i).2
    exact_mod_cast hessianImageIn_finrank hom (U i) line
  apply dimAtMost_subset (T := ⋃ i, (W i : Set (Vec k n))) _ (dimAtMost_iUnion_fin _ dims)
  intro x hx
  obtain ⟨i,hit⟩ : ∃ i, hessian F x *ᵥ z i ≠ 0 := by
    by_contra! all
    have incl : Submodule.span k (Set.range z) ≤ (hessian F x).mulVecLin.ker :=
      Submodule.span_le.mpr (fun _ ⟨i,hi⟩ ↦ hi ▸ all i)
    rw [spans] at incl
    exact hx.1 ((cubicHessian_self_zero_iff hom x).mp (incl (Submodule.subset_span (s := S) hx)))
  let v := hessian F x *ᵥ z i
  have src : k ∙ v ≤ (hessian F x).mulVecLin.range :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨z i,rfl⟩)
  have dst : k ∙ v ≤ U i :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨x,cubicHessian_mul_swap hom (z i) x⟩)
  have same := Submodule.eq_of_le_of_finrank_le src (by
    rw [Matrix.finrank_range_mulVecLin,finrank_span_singleton hit]
    exact hx.2)
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  intro y
  rw [cubicHessianMap_apply hom]
  exact (same ▸ dst : (hessian F x).mulVecLin.range ≤ U i) ⟨y,rfl⟩

/-- The second assertion of `Claim.codimFourShifts`, including the rank-zero vertex.
Here the singular cone has vector dimension b+1 and n=b+6. -/
theorem codimFour_rankOneHessian {K : Type} [Field K] [CharZero K] {n b : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) (cod : singularCodim F 4)
    (ambient : n=b+6) (vertexDim : n-effective F<b) :
    codimAtLeast {x | (hessian (geometric F) x).rank ≤ 1} 6 := by
  let G := geometric F
  obtain ⟨d,hd,dim⟩ := cod
  have ds : d=b+1 := by omega
  have low : n-effective G<b := by rwa [show effective G=effective F from effective_baseChange F]
  have sing := singularLowHessian_dimension (hom.map (algebraMap K (Alg K))) low (ds ▸ hd.le)
  have smooth := nonsingularRankOneHessian_dimension (hom.map (algebraMap K (Alg K)))
  have fits : n-effective G+1≤b := by omega
  have cap := dimAtMost_union sing (dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost smooth).trans
    (by exact_mod_cast fits)))
  refine Or.inr ⟨by omega,?_⟩
  rw [show n-6=b by omega]
  apply le_trans (affineDim_mono ?_) (affineDim_le_of_dimAtMost cap)
  intro x hx
  by_cases hs : x∈singularCone G
  · exact Or.inl ⟨hs,twoRowMinorsZero_of_rank hx⟩
  · exact Or.inr ⟨hs,hx⟩

end DimensionGrowth
