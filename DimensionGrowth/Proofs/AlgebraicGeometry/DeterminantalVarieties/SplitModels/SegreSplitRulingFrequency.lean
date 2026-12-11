/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitRulingChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisFrequency
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! Four independent coefficients on the split common-factor locus,
with the displacement and the given output held fixed. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth
variable {k : Type} [Field k]

def segreSplitRulingFrequency (s : Bool) (P Y V : Vec k 2) : Vec k (4+4) →ₗ[k] Vec k 4 where
  toFun z := segreRulingTwist s P Y V (front z) (back z)
  map_add' z w := by funext i;fin_cases i <;> simp [segreRulingTwist,back,front,dot,add_mul,Finset.sum_add_distrib]; ring
  map_smul' a z := by funext i;fin_cases i <;> simp [segreRulingTwist,back,front,dot,mul_add,mul_assoc,Finset.mul_sum]

private theorem binaryPairing_onto (V Y : Vec k 2) (ind : segreRulingDet V Y≠0) (a b : k) :
    ∃ D : Vec k 2,dot D V=a ∧ dot D Y=b := by
  refine ⟨![(a*Y 1-b*V 1)/segreRulingDet V Y,(b*V 0-a*Y 0)/segreRulingDet V Y],?_⟩
  constructor <;> simp only [dot,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] <;>
    field_simp [ind] <;> dsimp only [segreRulingDet] <;> ring

/-- The four conditions remain independent in either binary order. -/
theorem segreSplitRulingFrequency_onto (s : Bool) (P Y V : Vec k 2) (np : P≠0) (ind : segreRulingDet V Y≠0) :
    Function.Surjective (segreSplitRulingFrequency s P Y V) := by
  obtain ⟨i,ni⟩ := Function.ne_iff.mp np
  change P i≠0 at ni
  intro v
  obtain ⟨B,bv,by'⟩ := binaryPairing_onto V Y ind (v 1) (v 2)
  obtain ⟨D,dv,dy⟩ := binaryPairing_onto V Y ind 0 (v 3)
  let A : Vec k 2 := Pi.single i (v 0/P i)
  let w := segreAxisBlocks s A B
  let d : Vec k 4 := Pi.single (rulingEntry s i 0) (D 0/P i)+Pi.single (rulingEntry s i 1) (D 1/P i)
  have dp (z : Vec k 2) : dot d (segreRulingTensor s P z)=dot D z := by
    change (Pi.single (rulingEntry s i 0) _+Pi.single (rulingEntry s i 1) _ : Vec k 4) ⬝ᵥ segreRulingTensor s P z=_
    rw [add_dotProduct,single_dotProduct,single_dotProduct,rulingEntry_value,rulingEntry_value]
    simp only [dot,Fin.sum_univ_two]
    field_simp [ni]
  have fro : dot A P=v 0 := by change (Pi.single i (v 0/P i) : Vec k 2) ⬝ᵥ P=_;rw [single_dotProduct,div_mul_cancel₀ _ ni]
  have empty (u : Vec k 2) : dot u 0=0 := dotProduct_zero _
  refine ⟨Fin.append d w,?_⟩
  change segreRulingTwist _ _ _ _ (front (Fin.append d w)) (back (Fin.append d w))=v
  rw [show front (Fin.append d w)=d from funext (Fin.append_left d w),show back (Fin.append d w)=w from funext (Fin.append_right d w)]
  funext j;fin_cases j <;> simp [segreRulingTwist,w,axis_dot_blocks,fro,empty,dp,bv,by',dv,dy]

theorem segreSplitRulingFrequency_codim [Infinite k] (s : Bool) (P Y V : Vec k 2)
    (np : P≠0) (ind : segreRulingDet V Y≠0) : codimAtLeast {z | segreSplitRulingFrequency s P Y V z=0} 4 := by
  let L := segreSplitRulingFrequency s P Y V
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (segreSplitRulingFrequency_onto s P Y V np ind),finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have cap : affineDim (L.ker : Set (Vec k (4+4)))≤4 := (subspace_affineDim L.ker).le.trans
    (by exact_mod_cast (show finrank k L.ker≤4 by omega))
  exact Or.inr ⟨by decide,cap⟩

end DimensionGrowth
