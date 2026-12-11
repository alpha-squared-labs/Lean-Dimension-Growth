/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RectangularShears
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RectangularWidths
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! The contribution with a specified shortest active coordinate.
All points are still counted in their original K-vector space. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

def rectangularPivot {K : Type} [Field K] [NumberField K] {m : ℕ}
    (S : Set (Vec K m)) (T : Vec ℝ m) (j : Fin m) : Set (Vec K m) :=
  {x ∈ S ∩ rectBox T | x j ≠ 0 ∧ ∀ i, T i < T j → x i = 0}

/-- A choice for each side gives one linear change of coordinates.
Coordinates on sides narrower than the pivot stay zero. -/
theorem rectangularPivotCover {K : Type} [Field K] [NumberField K] {m : ℕ}
    (S : Set (Vec K m)) (e : Vec K m ≃ₗ[K] Vec K m) (T : Vec ℝ m) (j : Fin m)
    (V : Fin m → Finset (ℕ × K)) {W E : ℝ} (unit : 0 ≤ W) (cap : T j ≤ W)
    (nonzero : ∀ i a, a ∈ V i → a.1 ≠ 0)
    (compress : ∀ i x z, integralWidth x (T i) → integralWidth z (T j) → z ≠ 0 →
      ∃ a ∈ V i, integralWidth ((x-a.2*z)/a.1) W)
    (count : ∀ f : Vec K m ≃ₗ[K] Vec K m,
      CardBound ((f '' S) ∩ {y ∈ integralBox K m W | ∀ i, T i < T j → y i = 0}) E) :
    CardBound (rectangularPivot (e '' S) T j) ((∏ i, ((V i).card:ℝ))*E) := by
  classical
  let P := (i : Fin m) → ↥(V i)
  let q (v : P) (i : Fin m) := ((v i).val.1 : K)
  let b (v : P) (i : Fin m) := if T i < T j then 0 else (v i).val.2
  let f (v : P) := rectangularShearEquiv j (q v) (b v) (fun i ↦ by
    change ((v i).val.1 : K) ≠ 0
    exact_mod_cast nonzero i (v i).val (v i).property)
  let target (v : P) := (((e.trans (f v)) '' S) ∩
    {y ∈ integralBox K m W | ∀ i, T i < T j → y i = 0})
  let sectionPts (v : P) := f v ⁻¹' target v
  have each (v : P) : CardBound (sectionPts v) E := by
    have localPts := count (e.trans (f v))
    refine ⟨localPts.1.preimage (f v).injective.injOn, ?_⟩
    change (((f v ⁻¹' target v).ncard):ℝ) ≤ E
    rw [Set.ncard_preimage_of_injective_subset_range (f v).injective (by simp [(f v).surjective.range_eq])]
    exact localPts.2
  have zero : integralWidth (0:K) W := ⟨isIntegral_zero, fun place ↦ by
    rw [map_zero, zero_pow finrank_pos.ne']; exact unit⟩
  have cover : ∀ x ∈ rectangularPivot (e '' S) T j, ∃ v, x ∈ sectionPts v := by
    rintro x ⟨⟨⟨s,hs,eq⟩,box⟩,pivot,small⟩
    choose a inside size using fun i ↦ compress i (x i) (x j) (box i) (box j) pivot
    let v : P := fun i ↦ ⟨a i, inside i⟩
    have outside (i) (h : T i < T j) : f v x i = 0 := by
      have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
      simp [f, rectangularShearEquiv_apply, ne, b, h, small i h]
    have bounded (i) : integralWidth (f v x i) W := by
      by_cases same : i = j
      · subst i
        simpa [f,rectangularShearEquiv_apply] using
          (show integralWidth (x j) W from ⟨(box j).1,fun w ↦ ((box j).2 w).trans cap⟩)
      by_cases h : T i < T j
      · exact outside i h ▸ zero
      · simpa [f,rectangularShearEquiv_apply,same,b,h,v,q] using size i
    exact ⟨v, ⟨s,hs,congrArg (f v) eq⟩, ⟨fun i ↦ (bounded i).1,fun i ↦ (bounded i).2⟩, outside⟩
  simpa only [P, Fintype.card_pi, Fintype.card_coe, Nat.cast_prod] using
    cardBound_of_finite_cover _ sectionPts cover each

end DimensionGrowth
