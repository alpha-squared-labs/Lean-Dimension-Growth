/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFlagHeights
import Mathlib.Algebra.BigOperators.Fin

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourParentWidths
public import DimensionGrowth.Sharp.ExtraShear
import Mathlib.Tactic

/-! Exact endpoint. Adapted from SevenfoldFourParentWidths. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven

private theorem count_spans_of_many_frames {α β : Type*} {T : Set β} {V : Set α}
    (f : α → β) {a m : ℝ} (bound : CardBound V a) (pos : 0 < m)
    (fibres : ∀ U ∈ T, ∃ E : Finset α, m ≤ E.card ∧ ∀ w ∈ E, w ∈ V ∧ f w = U) :
    CardBound T (a/m) := by
  classical
  have subset : T ⊆ f '' V := by
    intro U hU
    obtain ⟨E,size,all⟩ := fibres U hU
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (pos.trans_le size))
    exact ⟨w,all w hw⟩
  have fin := (bound.1.image f).subset subset
  let G := bound.1.toFinset
  have lower (U) (hU : U ∈ fin.toFinset) : m ≤ ((G.filter fun w ↦ f w = U).card:ℝ) := by
    obtain ⟨E,size,all⟩ := fibres U (fin.mem_toFinset.mp hU)
    apply size.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro w hw
    exact Finset.mem_filter.mpr ⟨bound.1.mem_toFinset.mpr (all w hw).1,(all w hw).2⟩
  refine ⟨fin,(le_div_iff₀ pos).mpr ?_⟩
  calc
    _ = ∑ _U ∈ fin.toFinset, m := by simp [← Set.ncard_eq_toFinset_card]
    _ ≤ ∑ U ∈ fin.toFinset, ((G.filter fun w ↦ f w = U).card:ℝ) := Finset.sum_le_sum lower
    _ ≤ (G.card:ℝ) := by
      exact_mod_cast ((Finset.sum_card_fiberwise_eq_card_filter G fin.toFinset f).le.trans (Finset.card_filter_le ..))
    _ ≤ _ := by simpa only [G,← Set.ncard_eq_toFinset_card] using bound.2

/-- Count the distinct three-row spans. Only existence of one bounded
basis per span is needed. Changing the basis must preserve membership
in the geometric exceptional locus. -/
theorem tripleCount (K : Type) [Field K] [NumberField K] (b : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (T : Set (Submodule K (Vec K 9))) (Z : Set (Vec (Alg K) 27))
      (L : Fin 3 → ℝ), 1 ≤ L 0 → Monotone L → complexity Z b → dimAtMost Z 16 →
      (∀ U ∈ T, ∃ z : Fin 3 → Vec K 9, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
        ∀ i, z i ∈ integralBox K 9 (L i)) →
      (∀ z : Fin 3 → Vec K 9, LinearIndependent K z → Submodule.span K (Set.range z) ∈ T → geometricFrame z ∈ Z) →
      CardBound T (C*L 0^3*L 1^5*L 2^8) := by
  obtain ⟨A,hA,shear⟩ := expand K
  obtain ⟨g,hg,grid⟩ := integralFrameGrid K b 3 9
  let C := g*A^16
  refine ⟨C,one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ hA),?_⟩
  intro T Z L unit order comp dim covers closed
  have lpos (i) := zero_lt_one.trans_le (unit.trans (order (Fin.zero_le i)))
  have apos := zero_lt_one.trans_le hA
  let widths : Fin 3 → ℝ := ![A * L 1,A * L 1,A * L 2]
  have enlarged (i) : A*L (max 1 i) ≤ widths i := by
    fin_cases i <;> exact le_rfl
  let V := {z : Fin 3 → Vec K 9 | geometricFrame z ∈ Z ∧ ∀ i, z i ∈ integralBox K 9 (widths i)}
  have upper : CardBound V (C*L 1^7*L 2^9) := by
    have h := grid Z 11 (A*L 1) widths (by decide) (one_le_mul_of_one_le_of_one_le hA
      (unit.trans (order (by decide)))) (fun i ↦ by
        fin_cases i
        · exact le_rfl
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left (order (by decide : (1:Fin 3) ≤ 2)) apos.le) comp (by norm_num; exact dim)
    convert h using 1
    rw [Fin.prod_univ_three]
    dsimp [widths,C]
    field_simp [(lpos 1).ne',apos.ne']
  let m := (∏ i, L i) / L 0^3 * (L 1/L 0)
  have mpos : 0 < m := mul_pos (div_pos (Finset.prod_pos fun i _ ↦ lpos i) (pow_pos (lpos 0) _)) (div_pos (lpos 1) (lpos 0))
  let span (z : Fin 3 → Vec K 9) := Submodule.span K (Set.range z)
  have counted := count_spans_of_many_frames (T := T) span upper mpos (by
    intro U hU
    obtain ⟨z,ind,hz,box⟩ := covers U hU
    obtain ⟨E,size,frames⟩ := shear z L unit order ind box
    refine ⟨E,size,?_⟩
    intro w hw
    obtain ⟨iw,eq,bounds⟩ := frames w hw
    refine ⟨⟨closed w iw ((eq.trans hz) ▸ hU),fun i ↦
      ⟨(bounds i).1,fun j v ↦ ((bounds i).2 j v).trans (enlarged i)⟩⟩,eq.trans hz⟩)
  apply counted.weaken
  dsimp only [m]
  rw [Fin.prod_univ_three]
  exact le_of_eq (by field_simp [(lpos 0).ne',(lpos 1).ne',(lpos 2).ne'])

end DimensionGrowth.SharpSeven
