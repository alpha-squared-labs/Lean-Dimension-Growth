/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixFibreBounds
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneImages
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! A traceless rank-one matrix with image in a fixed plane has at
most three parameters. On each normalized column chart the column
has one parameter and the row orthogonal to it has two. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {m : ℕ}

theorem determinantRankOne_planeTrace (W : Submodule k (Vec k 3)) (plane : finrank k W≤2)
    (L : Mat k 3 →ₗ[k] Vec k m) : dimAtMost
      (L '' {M : Mat k 3 | M.rank=1 ∧ (∀ b,M.col b∈W) ∧ M.trace=0}) 3 := by
  let base (j : Fin 3) := {u : Vec k 3 | u∈W ∧ u j=1}
  have dimU (j : Fin 3) : dimAtMost (base j) 1 := by
    rcases (base j).eq_empty_or_nonempty with empty|⟨u,hu⟩
    · exact Or.inl empty
    let f : W →ₗ[k] k := (LinearMap.proj j).comp W.subtype
    have nz : f≠0 := by
      intro nil
      have z : u j=0 := DFunLike.congr_fun nil (⟨u,hu.1⟩ : W)
      exact one_ne_zero (hu.2.symm.trans z)
    let D := f.ker.map W.subtype
    have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nz
    have eq : finrank k D=finrank k f.ker := (Submodule.equivMapOfInjective W.subtype W.subtype_injective f.ker).finrank_eq.symm
    have small : finrank k D≤1 := by omega
    apply determinantAffineDifference_dimension (d:=1) _ D small
    intro x hx y hy
    refine ⟨⟨x-y,W.sub_mem hx.1 hy.1⟩,?_,rfl⟩
    change x j-y j=0
    rw [hx.2,hy.2,sub_self]
  let U (a : Fin 3) : Poly k (3+2) := X (a.castAdd 2)
  let v (j : Fin 3) : Fin 3 → Poly k (3+2) := j.insertNth
    (-∑ a : Fin 2, U (j.succAbove a)*X (a.natAdd 3)) (fun a : Fin 2 ↦ X (a.natAdd 3))
  let B (j : Fin 3) := vecMulVec U (v j)
  let out (j : Fin 3) := parametrizedImage (a:=2) (base j) (determinantMatrixPolynomialImage L (B j))
  have cap (j : Fin 3) : dimAtMost (out j) 3 := dimAtMost_of_affineDim_le _
    ((parametrizedImage_dimension (a:=2) (base j) _).trans (add_le_add_left (affineDim_le_of_dimAtMost (dimU j)) 2))
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin out cap)
  rintro _ ⟨M,⟨rank,contained,trace⟩,rfl⟩
  obtain ⟨j,x,y,normal,eq⟩ := determinantRankOne_normalized M rank.le
  have ny : y≠0 := by rintro rfl; rw [eq,vecMulVec_zero,rank_zero] at rank; contradiction
  obtain ⟨b,nb⟩ := Function.ne_iff.mp ny
  change y b≠0 at nb
  have col : y b • x=M.col b := by
    ext a
    simp [eq,vecMulVec,Matrix.col,mul_comm]
  have inside : x∈W := (W.smul_mem_iff nb).mp (col.symm ▸ contained b)
  have tr : ∑ a : Fin 3, x a*y a=0 := by simpa [eq,Matrix.trace,Matrix.diag,vecMulVec] using trace
  rw [Fin.sum_univ_succAbove _ j,normal,one_mul] at tr
  have pivot : -(∑ a : Fin 2, x (j.succAbove a)*y (j.succAbove a))=y j := by linear_combination -tr
  let t := y ∘ j.succAbove
  have row (a : Fin 3) : eval (Fin.append x t) (v j a)=y a := by
    refine Fin.succAboveCases j ?_ (fun s ↦ ?_) a
    · simpa only [v,Fin.insertNth_apply_same,map_neg,map_sum,map_mul,U,eval_X,Fin.append_left,
        Fin.append_right,t,Function.comp_apply] using pivot
    · simp [v,t]
  have evaluate : (B j).map (eval (Fin.append x t))=M := by
    rw [eq]
    ext a b
    change eval (Fin.append x t) (U a*v j b)=x a*y b
    rw [map_mul,row,show eval (Fin.append x t) (U a)=x a from by simp [U]]
  refine Set.mem_iUnion.mpr ⟨j,x,⟨inside,normal⟩,t,?_⟩
  exact funext fun i ↦ (determinantMatrixPolynomialImage_value L _ (Fin.append x t) i).trans
    (congrArg (fun M ↦ L M i) evaluate)

end DimensionGrowth
