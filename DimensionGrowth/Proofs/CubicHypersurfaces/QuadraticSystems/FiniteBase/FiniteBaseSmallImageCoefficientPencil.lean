/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImagePolarRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeGradientPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks

/-! The dimension of the rank-deficient members of a translated linear
family of quadratic forms, from the differential ranks of its outputs.
The bound also applies to translations that need not be symmetric. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [IsAlgClosed k] {t f : ℕ}

/-- A differential rank-g locus of dimension at most g+s gives a
codimension t-r-s locus of coefficients for rank at most r. -/
theorem quadraticPencil_rankCodim (M : NormalForms k t f) (D : Mat k t) (s r : ℕ) (enough : t≤f+s)
    (dim : ∀ g,dimAtMost {p | (jacobian M.outputs p).rank≤g} ((g+s : ℕ):ℤ)) :
    codimAtLeast {c : Vec k f | (quadricHessian k t (∑ i,c i • M.outputs i)+D).rank≤r} (t-r-s) := by
  let A (c : Vec k f) := quadricHessian k t (∑ i,c i • M.outputs i)+D
  let Z := {z : Vec k (f+t) | (jacobian M.outputs (back z))ᵀ *ᵥ front z= -(D *ᵥ back z)}
  let N := LinearMap.funLeft k k (Fin.natAdd f : Fin t → Fin (f+t))
  let G (j : Fin t) : Poly k (f+t) := (∑ i,X (i.castAdd t)*rename (Fin.natAdd f) (pderiv j (M.outputs i)))+
    ∑ u,C (D j u)*X (u.natAdd f)
  let C : Chart k (f+t) := ⟨List.ofFn G,[]⟩
  have value (z : Vec k (f+t)) (j) : eval z (G j)=
      ((jacobian M.outputs (back z))ᵀ *ᵥ front z) j+(D *ᵥ back (m:=f) z) j := by
    simp [G,jacobian,mulVec,dotProduct,back,front,mul_comm,eval_rename]
    rfl
  have eq : C.carrier=Z := by
    ext z
    simp [C,Chart.carrier,Z,funext_iff,value,add_eq_zero_iff_eq_neg]
  obtain ⟨b,bound⟩ := C.exists_bound
  have cz := eq ▸ Chart.complexity_carrier bound
  let R (g : Fin (f+1)) := Z∩(N ⁻¹' {p | (jacobian M.outputs p).rank=g.val})
  have component (g : Fin (f+1)) : dimAtMost (R g) ((f+s:ℕ):ℤ) := by
    obtain ⟨_,cg⟩ := M.outputRank_eq_constructible g
    have total : (g.val+s)+(f-g.val)=f+s := by omega
    rw [←total]
    apply incidence_dimension_over_tail _ ⟨_,cz.inter (complexity_linearPullback N cg)⟩ _ (dim g)
      (fun z hz ↦ (show (jacobian M.outputs (N z)).rank=g.val from hz.2).le)
    intro p
    by_cases rank : (jacobian M.outputs p).rank=g.val
    swap
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun c h ↦ rank (by
        have v := h.2
        change (jacobian M.outputs (back (Fin.append c p))).rank=g.val at v
        simpa only [show back (Fin.append c p)=p from funext (Fin.append_right c p)] using v)))
    let L := (jacobian M.outputs p)ᵀ.mulVecLin
    have null := L.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,rank_transpose,rank,finrank_fin_fun] at null
    have ker : finrank k L.ker=f-g.val := by change g.val+finrank k L.ker=f at null;omega
    apply dimAtMost_subset (T:={c | L c= -(D *ᵥ p)})
    · intro c h
      change (jacobian M.outputs p)ᵀ *ᵥ c= -(D *ᵥ p)
      have v := h.1
      change (jacobian M.outputs (back (Fin.append c p)))ᵀ *ᵥ front (Fin.append c p)= -_ at v
      simpa only [show front (Fin.append c p)=c from funext (Fin.append_left c p),
        show back (Fin.append c p)=p from funext (Fin.append_right c p)] using v
    exact ker ▸ affineLinearFibre_dimension L _
  have all : dimAtMost Z ((f+s:ℕ):ℤ) := by
    apply dimAtMost_subset _ (dimAtMost_iUnion_fin R component)
    intro z hz
    let nr := jacobian M.outputs (N z)
    exact Set.mem_iUnion.mpr ⟨⟨nr.rank,Nat.lt_succ_of_le (by simpa using nr.rank_le_height)⟩,hz,rfl⟩
  have slice (c : Vec k f) : {p | Fin.append c p∈Z}=((A c).mulVecLin.ker:Set _) := by
    ext p
    change (jacobian M.outputs (back (Fin.append c p)))ᵀ *ᵥ front (Fin.append c p)= -_ ↔ A c *ᵥ p=0
    rw [show front (Fin.append c p)=c from funext (Fin.append_left c p),
      show back (Fin.append c p)=p from funext (Fin.append_right c p),←add_eq_zero_iff_eq_neg]
    change _=_ ↔ (quadricHessian k t (∑ i,c i • M.outputs i)+D) *ᵥ p=0
    rw [add_mulVec]
    suffices (jacobian M.outputs p)ᵀ *ᵥ c=quadricHessian k t (∑ i,c i • M.outputs i) *ᵥ p by rw [this]
    rw [map_sum,Matrix.sum_mulVec]
    funext j
    simp only [mulVec,transpose_apply,dotProduct,Finset.sum_apply,map_smul,
      smul_eq_mul,Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show jacobian M.outputs p i j=((quadricHessian k t (M.outputs i))*ᵥ p) j from congrFun (M.jacobian_quadric_row p i) j]
    simp [mulVec,dotProduct,Finset.mul_sum,mul_comm,mul_left_comm]
  refine Or.inr ⟨by omega,?_⟩
  by_cases cost : t≤r+s
  · rw [show t-r-s=0 by omega,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)
  let v := t-r-1
  have total : (f-(t-r-s))+(v+1)=f+s := by dsimp [v];omega
  obtain ⟨_,cover⟩ := largeFibreCover f t _ (f-(t-r-s)) v
  obtain ⟨Y,_,bound,inc⟩ := cover k Z cz (total.symm ▸ all)
  apply (affineDim_mono (T:=Y) ?_).trans (affineDim_le_of_dimAtMost bound)
  intro c low
  apply inc
  intro small
  have upper := affineDim_le_of_dimAtMost small
  rw [slice,subspace_affineDim] at upper
  have h : finrank k (A c).mulVecLin.ker≤v := by exact_mod_cast upper
  have null := (A c).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at null
  change (A c).rank≤r at low
  dsimp [v] at h
  omega

/-- In particular, any affine translation of the original coefficient
pencil of a finite-base quaternary system has rank at most two only
on a proper closed subset. -/
theorem finiteBase_coefficientPencil_lowRank [NeZero (2:k)] (M : NormalForms k 4 f) (three : 3≤f)
    (finite : M.base.Finite) (D : Mat k 4) :
    codimAtLeast {c : Vec k f | (quadricHessian k 4 (∑ i,c i • M.outputs i)+D).rank≤2} 1 :=
  M.quadraticPencil_rankCodim D 1 2 (by omega) (M.finiteBase_jacobianRank_addOne finite)

end DimensionGrowth.NormalForms
