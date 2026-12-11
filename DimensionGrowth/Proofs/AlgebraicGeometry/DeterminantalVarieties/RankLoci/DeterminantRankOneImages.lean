/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneTraceSection
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import Mathlib.Data.Matrix.Basis

/-! The three normalized affine charts of the full ternary rank-one
cone and the coordinates of all their linear images. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

def ternaryMatrixFrame (k : Type) [Field k] : Vec k 9 ≃ₗ[k] Mat k 3 where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun M p := M ((finProdFinEquiv (m:=3) (n:=3)).symm p).1 ((finProdFinEquiv (m:=3) (n:=3)).symm p).2
  left_inv x := funext fun i ↦ congrArg x ((finProdFinEquiv (m:=3) (n:=3)).apply_symm_apply i)
  right_inv M := Matrix.ext fun i j ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def determinantMatrixPolynomialImage (R : Mat k 3 →ₗ[k] Vec k m) (B : Mat (Poly k n) 3) (i : Fin m) : Poly k n :=
  ∑ a, ∑ b, C (R (Matrix.single a b 1) i)*B a b

theorem determinantMatrixPolynomialImage_value (R : Mat k 3 →ₗ[k] Vec k m)
    (B : Mat (Poly k n) 3) (z : Vec k n) (i : Fin m) :
    eval z (determinantMatrixPolynomialImage R B i)=R (B.map (eval z)) i := by
  let M := B.map (eval z)
  have entries : ∑ a, ∑ b, M a b • (Matrix.single a b (1:k))=M := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using (Matrix.matrix_eq_sum_single M).symm
  have outputs : (∑ a, ∑ b, M a b • R (Matrix.single a b 1))=R M := by
    simpa only [map_sum,map_smul] using congrArg R entries
  simp only [determinantMatrixPolynomialImage,map_sum,map_mul,eval_C]
  simpa only [M,Matrix.map_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun outputs i

theorem determinantMatrixPolynomialImage_degree (R : Mat k 3 →ₗ[k] Vec k m)
    (B : Mat (Poly k n) 3) {d : ℕ} (entries : ∀ a b, (B a b).totalDegree≤d) (i) :
    (determinantMatrixPolynomialImage R B i).totalDegree≤d :=
  totalDegree_finsetSum_le fun a _ ↦ totalDegree_finsetSum_le fun b _ ↦
    (totalDegree_mul ..).trans (by simpa using entries a b)

theorem determinantRankOne_image_dimension [Infinite k] (R : Mat k 3 →ₗ[k] Vec k m) :
    dimAtMost (R '' {M : Mat k 3 | M.rank≤1}) 5 := by
  let u (j : Fin 3) : Fin 3 → Poly k 5 := j.insertNth 1 (fun a : Fin 2 ↦ X (a.castAdd 3))
  let v (b : Fin 3) : Poly k 5 := X (b.natAdd 2)
  let B (j : Fin 3) := vecMulVec (u j) v
  let F (j : Fin 3) := determinantMatrixPolynomialImage R (B j)
  let T (j : Fin 3) := parametrizedImage (a:=0) (Set.univ : Set (Vec k 5)) (F j)
  have dim (j : Fin 3) : dimAtMost (T j) 5 := dimAtMost_of_affineDim_le _
    ((parametrizedImage_dimension (a:=0) (Set.univ : Set (Vec k 5)) (F j)).trans (by simp [affineDim_univ]))
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin T dim)
  rintro _ ⟨M,rank,rfl⟩
  obtain ⟨j,x,y,normal,eq⟩ := determinantRankOne_normalized M rank
  let z := Fin.append (x ∘ j.succAbove) y
  have coords : (B j).map (eval z)=M := by
    rw [eq]
    ext a b
    refine Fin.succAboveCases j ?_ (fun s ↦ ?_) a <;>
      simp [B,u,v,z,vecMulVec,Fin.append_left,Fin.append_right,normal]
  refine Set.mem_iUnion.mpr ⟨j,z,Set.mem_univ _,0,?_⟩
  rw [show Fin.append z (0 : Vec k 0)=z from funext (fun i ↦ Fin.append_left z 0 i)]
  exact funext fun i ↦ (determinantMatrixPolynomialImage_value R _ z i).trans (congrArg (fun M ↦ R M i) coords)

end DimensionGrowth
