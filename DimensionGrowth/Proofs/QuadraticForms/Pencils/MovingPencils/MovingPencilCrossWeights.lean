/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilResidualWeights
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilCrossFunctionals

/-! Weight budgets for both cross ranks of the rank-five moving
pencil. The two order-three minors at cross rank two are chosen from
the actual cross pairings, with no prescribed order on the weights. -/

public noncomputable section
open Matrix Module Submodule
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem binaryWeights_max (u : Vec ℝ 2) : ∃ i, u i=max (u 0) (u 1) := by
  rcases le_total (u 0) (u 1) with h | h
  · exact ⟨1,(max_eq_right h).symm⟩
  · exact ⟨0,(max_eq_left h).symm⟩

private theorem binaryWeights_min (u : Vec ℝ 2) (i : Fin 2) : min (u 0) (u 1) ≤ u i := by
  fin_cases i
  · exact min_le_left ..
  · exact min_le_right ..

private theorem movingCross_rowWeight (H : Fin 2 → Fin 2 → Vec k 3) (i : Fin 2)
    (ind : LinearIndependent k (H i)) (all : span k (Set.range (fun ij : Fin 2 × Fin 2 ↦ H ij.1 ij.2))=⊤)
    (u z : Vec ℝ 2) (a : Vec ℝ 3) (cost : ∀ h j l, H h j l≠0 → u h+z j+a l≤1) :
    (∑ l,a l)+(u 0+u 1)+u i+(z 0+z 1)+min (z 0) (z 1)≤3 := by
  classical
  let S := span k (Set.range (H i))
  obtain ⟨h,j,out⟩ : ∃ h j, H h j∉S := by
    by_contra! cover
    have le : ⊤ ≤ S := all ▸ span_le.mpr (fun _ ⟨ij,eq⟩ ↦ eq ▸ cover ij.1 ij.2)
    have ds : finrank k S=2 := (finrank_span_eq_card ind).trans (Fintype.card_fin _)
    rw [top_unique le,finrank_top,finrank_fin_fun] at ds
    omega
  have diff : h≠i := fun eq ↦ out (eq.symm ▸ subset_span (Set.mem_range_self j))
  let M : Mat k 3 := Matrix.of (Fin.cons (H h j) (H i))
  have independent : LinearIndependent k M.row := linearIndependent_finCons.mpr ⟨ind,out⟩
  have nz := ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_row_iff_isUnit.mp independent)).ne_zero
  let b : Vec ℝ 3 := Fin.cons (u h+z j) (fun s ↦ u i+z s)
  have bound := movingDeterminantWeight M nz b a (by
    intro m l hit
    cases m using Fin.cases with
    | zero => exact cost h j l hit
    | succ s => exact cost i s l hit)
  have pair : u h+u i=u 0+u 1 := by
    fin_cases h <;> fin_cases i <;> first | exact (diff rfl).elim | rfl | exact add_comm ..
  rw [Fin.sum_univ_three] at bound
  change (u h+z j+(u i+z 0)+(u i+z 1))+(∑ l,a l)≤(3:ℝ) at bound
  linarith only [bound,pair,binaryWeights_min z j]

/-- The rank-two cross block with a regular scalar residual block gives
the five-halves bound on total weight after deleting the largest column. -/
theorem twoCrossBlock_weight (H : Fin 2 → Fin 2 → Vec k 3)
    (row : ∀ i,LinearIndependent k (H i)) (col : ∀ j,LinearIndependent k (fun i ↦ H i j))
    (all : span k (Set.range (fun ij : Fin 2 × Fin 2 ↦ H ij.1 ij.2))=⊤)
    (u z : Vec ℝ 2) (a : Vec ℝ 3) (ω M : ℝ)
    (cost : ∀ i j l, H i j l≠0 → u i+z j+a l≤1) (cap : ∀ l, a l≤M)
    (nonneg : ∀ i,0≤u i) (regular : 2*ω+min (u 0) (u 1)≤1) :
    (u 0+u 1)+(z 0+z 1)+(∑ l,a l)+ω-M≤5/2 := by
  obtain ⟨i,heavy⟩ := binaryWeights_max u
  obtain ⟨j,high⟩ := binaryWeights_max z
  have rev : Set.range (fun ij : Fin 2 × Fin 2 ↦ H ij.2 ij.1)=Set.range (fun ij : Fin 2 × Fin 2 ↦ H ij.1 ij.2) :=
    Set.ext fun x ↦ ⟨fun ⟨p,e⟩ ↦ ⟨p.swap,e⟩,fun ⟨p,e⟩ ↦ ⟨p.swap,e⟩⟩
  have first := movingCross_rowWeight H i (row i) all u z a cost
  have other := movingCross_rowWeight (fun q p ↦ H p q) j (col j) (rev ▸ all) z u a
    (fun q p l nz ↦ by simpa only [add_comm (z q) (u p)] using cost p q l nz)
  have totalA := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) ↦ cap l)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at totalA
  norm_num only [Nat.cast_ofNat] at totalA
  rw [heavy] at first
  rw [high] at other
  linarith only [first,other,max_add_min (u 0) (u 1),max_add_min (z 0) (z 1),
    totalA,regular,le_min (nonneg 0) (nonneg 1)]

/-- At cross rank one, the larger normal weight pairs with one of the
two radical columns. The ternary determinant pays twice the three
residual weights. -/
theorem oneCrossBlock_weight (H : Fin 2 → Vec k 2) (nonzero : ∀ i,H i≠0) (u a : Vec ℝ 2) (z M : ℝ) (d : Vec ℝ 3)
    (cost : ∀ i l,H i l≠0 → u i+z+a l≤1) (cap : ∀ l,a l≤M) (nonneg : ∀ i,0≤u i)
    (regular : 3*min (u 0) (u 1)+2*(∑ i,d i)≤3) :
    (u 0+u 1)+z+(a 0+a 1)+(∑ i,d i)-M≤5/2 := by
  obtain ⟨i,heavy⟩ := binaryWeights_max u
  obtain ⟨l,hit⟩ : ∃ l,H i l≠0 := by
    by_contra! van
    exact nonzero i (funext van)
  have other : a 0+a 1≤a l+M := by
    fin_cases l
    · change a 0+a 1≤a 0+M
      exact add_le_add_right (cap 1) _
    · change a 0+a 1≤a 1+M
      linarith only [cap 0]
  have bound := cost i l hit
  rw [heavy] at bound
  linarith only [bound,other,regular,max_add_min (u 0) (u 1),le_min (nonneg 0) (nonneg 1)]

end DimensionGrowth
