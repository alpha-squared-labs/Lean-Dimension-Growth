/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoLifts
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! At fixed rank-two displacement an entire trace-zero rank-one
pencil leaves at most four frequency coordinates after quotient.
For a scalar compression the corresponding bound is five. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

private theorem fixedTensorTraceSpace (u : Vec k 3) (nz : u≠0) :
    ∃ D : Submodule k (Mat k 3), finrank k D≤2 ∧
      ∀ y : Vec k 3, (vecMulVec u y).trace=0 → vecMulVec u y∈D := by
  let f := dotProductBilin k k u
  let T := vecMulVecBilin k k u (n:=Fin 3)
  have nonzero : f≠0 := by
    intro zero
    apply nz
    funext i
    simpa only [f,dotProductBilin_apply_apply,dotProduct_single,mul_one,Pi.zero_apply] using
      (show f (Pi.single i 1)=0 from DFunLike.congr_fun zero (Pi.single i 1))
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  rw [finrank_fin_fun] at dim
  refine ⟨f.ker.map T,(Submodule.finrank_map_le ..).trans (by omega),?_⟩
  intro y trace
  exact ⟨y,by change u ⬝ᵥ y=0; simpa only [trace_vecMulVec] using trace,rfl⟩

theorem determinantRankTwo_denseLowFibre (H N : Mat k 3) (rank : H.rank=2) (direction : (N*H).rank=1) :
    dimAtMost {a : Vec k 9 | let B := ternaryMatrixFrame k a; ∀ t : k,
      ((B+t • N)*H).rank≤1 ∧ ((B+t • N)*H).trace=0} 5 := by
  let K := ternaryMatrixFrame k
  obtain ⟨j,u,v,normal,fact⟩ := determinantRankOne_normalized (N*H) direction.le
  have nu : u≠0 := by rintro rfl; simp at normal
  have nv : v≠0 := by rintro rfl; rw [fact,vecMulVec_zero,rank_zero] at direction; contradiction
  obtain ⟨U,dU,inU⟩ := fixedTensorTraceSpace u nu
  obtain ⟨V,dV,inV⟩ := fixedTensorTraceSpace v nv
  let τ := transposeLinearEquiv (Fin 3) (Fin 3) k k
  let S := U.map K.symm.toLinearMap
  let T := (V.map τ.toLinearMap).map K.symm.toLinearMap
  have du : finrank k S≤2 := (Submodule.finrank_map_le ..).trans dU
  have dv : finrank k T≤2 := (Submodule.finrank_map_le ..).trans ((Submodule.finrank_map_le ..).trans dV)
  have dim : dimAtMost ((S : Set (Vec k 9))∪T) 2 := dimAtMost_union
    (Or.inr ⟨_,subspace_affineDim S,by exact_mod_cast du⟩) (Or.inr ⟨_,subspace_affineDim T,by exact_mod_cast dv⟩)
  apply dimAtMost_subset _ (determinantRankTwo_productLifts (d:=2) H rank _ dim)
  intro a all
  let J := (K a)*H
  have head : J.rank≤1 ∧ J.trace=0 := by simpa only [zero_smul,add_zero] using all 0
  have next : (J+vecMulVec u v).rank≤1 := by simpa only [one_smul,add_mul,fact] using (all 1).1
  rcases determinantRankOne_pencil J u v nu nv head.1 next with ⟨y,col⟩|⟨x,row⟩
  · exact Or.inl ⟨J,col.symm ▸ inU y (col ▸ head.2),rfl⟩
  · have flipped : (vecMulVec x v)ᵀ=vecMulVec v x := Matrix.ext fun i j ↦ mul_comm _ _
    have p : Jᵀ=vecMulVec v x := (congrArg Matrix.transpose row).trans flipped
    have mem : Jᵀ∈V := p.symm ▸ inV x (p ▸ J.trace_transpose.trans head.2)
    exact Or.inr ⟨J,⟨Jᵀ,mem,J.transpose_transpose⟩,rfl⟩

theorem determinantRankTwo_scalarFibre_dimension (H : Mat k 3) (rank : H.rank=2) :
    dimAtMost {a : Vec k 9 | ∃ c : k, H*ternaryMatrixFrame k a*H=c • H} 6 := by
  obtain ⟨W,dim,inc⟩ := determinantRankTwo_scalarFibre H rank
  let S := W.comap (ternaryMatrixFrame k).toLinearMap
  have cap : finrank k S≤6 := by
    change finrank k (W.comap (ternaryMatrixFrame k).toLinearMap)≤6
    rw [Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq]
    exact dim
  apply dimAtMost_subset (T:=(S : Set (Vec k 9))) (fun a mem ↦ inc _ mem)
    (Or.inr ⟨_,subspace_affineDim S,by exact_mod_cast cap⟩)

end DimensionGrowth
