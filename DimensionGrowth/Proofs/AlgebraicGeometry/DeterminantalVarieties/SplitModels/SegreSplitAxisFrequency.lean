/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! Three independent frequency conditions in the elementary
axis estimate. They persist when the two second factors coincide. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

def segreSplitAxisFrequency (swap : Bool) (Y X V : Vec k 2) : Vec k (4+4) →ₗ[k] Vec k 3 where
  toFun p := ![dot (back p) (segreAxisBlocks swap X 0),dot (back p) (segreAxisBlocks swap 0 V),
    dot (front p) (segreRulingTensor swap X Y)]
  map_add' p q := by
    funext i;fin_cases i <;> simp [dot,front,back,add_mul,Finset.sum_add_distrib]
  map_smul' c p := by
    funext i;fin_cases i <;> simp [dot,front,back,Finset.mul_sum,mul_assoc]

private theorem axis_dot_blocks (swap : Bool) (a b A B : Vec k 2) :
    dot (segreAxisBlocks swap a b) (segreAxisBlocks swap A B)=dot a A+dot b B := by
  cases swap <;> simp [dot,segreAxisBlocks,Fin.sum_univ_succ] <;> ring

/-- U, J and C in the split-axis phase give a surjection for fixed
nonzero X, V and Y, independently of the relative directions V and Y. -/
theorem segreSplitAxis_frequency_onto (swap : Bool) (Y X V : Vec k 2) (ny : Y≠0) (nx : X≠0) (nv : V≠0) :
    Function.Surjective (segreSplitAxisFrequency swap Y X V) := by
  obtain ⟨i,xi⟩ := Function.ne_iff.mp nx
  obtain ⟨j,vj⟩ := Function.ne_iff.mp nv
  obtain ⟨u,yu⟩ := Function.ne_iff.mp ny
  change X i≠0 at xi
  change V j≠0 at vj
  change Y u≠0 at yu
  let T := segreRulingTensor swap X Y
  let c := rulingEntry swap i u
  have nz : T c≠0 := (rulingEntry_value swap X Y i u).trans_ne (mul_ne_zero xi yu)
  intro v
  let A : Vec k 2 := Pi.single i (v 0/X i)
  let B : Vec k 2 := Pi.single j (v 1/V j)
  let w := segreAxisBlocks swap A B
  let d : Vec k 4 := Pi.single c (v 2/T c)
  refine ⟨Fin.append d w,?_⟩
  have read : segreSplitAxisFrequency swap Y X V (Fin.append d w)=
      ![dot w (segreAxisBlocks swap X 0),dot w (segreAxisBlocks swap 0 V),dot d T] := by
    change ![_,_,_]=_
    rw [show front (Fin.append d w)=d from funext (Fin.append_left d w),
      show back (Fin.append d w)=w from funext (Fin.append_right d w)]
  rw [read]
  have da : dot A X=v 0 := by
    change (Pi.single i (v 0/X i) : Vec k 2) ⬝ᵥ X=_
    rw [single_dotProduct,div_mul_cancel₀ _ xi]
  have db : dot B V=v 1 := by
    change (Pi.single j (v 1/V j) : Vec k 2) ⬝ᵥ V=_
    rw [single_dotProduct,div_mul_cancel₀ _ vj]
  have dt : dot d T=v 2 := by
    change (Pi.single c (v 2/T c) : Vec k 4) ⬝ᵥ T=_
    rw [single_dotProduct,div_mul_cancel₀ _ nz]
  have d0 (u : Vec k 2) : dot u 0=0 := dotProduct_zero _
  funext t;fin_cases t <;> simp [w,axis_dot_blocks,da,db,dt,d0]

/-- For fixed nonzero binary parameters the large row lies in this
codimension-three linear subspace of the remaining eight coordinates. -/
theorem segreSplitAxis_frequency_codim [Infinite k] (swap : Bool) (Y X V : Vec k 2)
    (ny : Y≠0) (nx : X≠0) (nv : V≠0) :
    codimAtLeast {p | segreSplitAxisFrequency swap Y X V p=0} 3 := by
  let L := segreSplitAxisFrequency swap Y X V
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (segreSplitAxis_frequency_onto swap Y X V ny nx nv),finrank_top,
    finrank_fin_fun,finrank_fin_fun] at dim
  have cap : affineDim (L.ker : Set (Vec k (4+4)))≤5 := (subspace_affineDim L.ker).le.trans
    (by exact_mod_cast (show finrank k L.ker≤5 by omega))
  exact Or.inr ⟨by decide,cap⟩

end DimensionGrowth
