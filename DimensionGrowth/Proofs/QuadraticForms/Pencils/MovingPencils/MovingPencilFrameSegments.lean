/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilQuotientFrame
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Consecutive groups of a weighted flag basis give genuine quotient
bases. This identifies the cross and residual columns without making
any further basis change in the arithmetic coordinates. -/

public noncomputable section
open Module Submodule
namespace DimensionGrowth

variable {k : Type} [Field k] {n r : ℕ}

/-- Consecutive column indices, beginning at `a`. -/
@[expose] def pencilSegmentIndex (a r : ℕ) (bound : a+r≤n) : Fin r ↪ Fin n where
  toFun i := ⟨a+i.val,by omega⟩
  inj' i j eq := Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

theorem pencilSegmentIndex_range (a r : ℕ) (bound : a+r≤n) :
    Set.range (pencilSegmentIndex a r bound)={i : Fin n | a ≤ i.val ∧ i.val < a+r} := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt a⟩
  · rintro ⟨lower,upper⟩
    refine ⟨⟨i.val-a,by omega⟩,Fin.ext ?_⟩
    change a+(i.val-a)=i.val
    omega

/-- The indicated slice is a basis of a complement to the next
flag term. Its span and the following tail are disjoint. -/
theorem pencilSegment_complement (x : Fin n → Vec k n) (generate : span k (Set.range x)=⊤)
    (a r : ℕ) (bound : a+r≤n) :
    let y := x ∘ pencilSegmentIndex a r bound
    LinearIndependent k y ∧ Disjoint (span k (Set.range y)) (columnTailSpan x (a+r)) ∧
      span k (Set.range y) ⊔ columnTailSpan x (a+r)=columnTailSpan x a := by
  let J := pencilSegmentIndex a r bound
  have li : LinearIndependent k x := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,generate,finrank_top,finrank_fin_fun,Fintype.card_fin])
  refine ⟨li.comp J J.injective,?_,?_⟩
  · rw [Set.range_comp,columnTailSpan]
    apply li.disjoint_span_image
    rw [pencilSegmentIndex_range]
    exact Set.disjoint_left.mpr fun i hi hj ↦ (Nat.not_lt_of_ge hj) hi.2
  · rw [Set.range_comp,columnTailSpan,columnTailSpan,←span_union,←Set.image_union,pencilSegmentIndex_range]
    apply congrArg (fun s : Set (Fin n) ↦ span k (x '' s))
    ext i
    change (a ≤ i.val ∧ i.val < a+r ∨ a+r ≤ i.val) ↔ a ≤ i.val
    omega

theorem pencilTailBasis (x : Fin n → Vec k n) (generate : span k (Set.range x)=⊤)
    (a r : ℕ) (width : a+r=n) :
    let y := x ∘ pencilSegmentIndex a r width.le
    LinearIndependent k y ∧ span k (Set.range y)=columnTailSpan x a := by
  obtain ⟨ind,_,spec⟩ := pencilSegment_complement x generate a r width.le
  refine ⟨ind,?_⟩
  have endTail : columnTailSpan x (a+r)=⊥ := by
    rw [width,columnTailSpan,show {i : Fin n | n ≤ i.val}=∅ from Set.eq_empty_iff_forall_notMem.mpr
      (fun i h ↦ (Nat.not_le_of_lt i.isLt) h),Set.image_empty,span_empty]
  simpa only [endTail,sup_bot_eq] using spec

/-- Sum the original weights once, in their four consecutive groups. -/
theorem pencilSegment_weightSum (w : Vec ℝ n) (a b c d : ℕ) (total : a+b+c+d=n) :
    (∑ i,w i) =
      (∑ i,w (pencilSegmentIndex 0 a (by omega) i))+(∑ i,w (pencilSegmentIndex a b (by omega) i))+
      (∑ i,w (pencilSegmentIndex (a+b) c (by omega) i))+(∑ i,w (pencilSegmentIndex (a+b+c) d total.le i)) := by
  let f (j : ℕ) := if h : j<n then w ⟨j,h⟩ else 0
  have val (i : Fin n) : f i.val=w i := by simp [f,i.isLt]
  have run (p r : ℕ) (hr : p+r≤n) : (∑ i,w (pencilSegmentIndex p r hr i))=
      ∑ j∈Finset.range r,f (p+j) := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ (val (pencilSegmentIndex p r hr i)).symm
  have full : (∑ i,w i)=∑ j∈Finset.range n,f j := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ (val i).symm
  rw [full,run,run,run,run,←total,Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
  simp only [Nat.zero_add]

end DimensionGrowth
