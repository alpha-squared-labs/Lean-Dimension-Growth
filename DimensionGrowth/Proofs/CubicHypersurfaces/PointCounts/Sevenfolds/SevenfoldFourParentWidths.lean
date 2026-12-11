/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFlagHeights
import Mathlib.Algebra.BigOperators.Fin

/-! The three normals of a five-space in the sevenfold count with large Gauss image. The grid uses the middle
width as its scale. Shears use the actual first width, before enlargement.
This gives a square of the eight-width product for a frame locus of
affine dimension at most sixteen. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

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
theorem sevenfold_threeNormalSpanCount (K : Type) [Field K] [NumberField K] (b : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (T : Set (Submodule K (Vec K 9))) (Z : Set (Vec (Alg K) 27))
      (L : Fin 3 → ℝ), 1 ≤ L 0 → Monotone L → complexity Z b → dimAtMost Z 16 →
      (∀ U ∈ T, ∃ z : Fin 3 → Vec K 9, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
        ∀ i, z i ∈ integralBox K 9 (L i)) →
      (∀ z : Fin 3 → Vec K 9, LinearIndependent K z → Submodule.span K (Set.range z) ∈ T → geometricFrame z ∈ Z) →
      CardBound T (C*(L 0*L 1*(L 2)^6)^2) := by
  obtain ⟨A,hA,shear⟩ := integralFrameMultiplicity K
  obtain ⟨g,hg,grid⟩ := integralFrameGrid K b 3 9
  let C := g*A^16
  refine ⟨C,one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ hA),?_⟩
  intro T Z L unit order comp dim covers closed
  have lpos (i) := zero_lt_one.trans_le (unit.trans (order (Fin.zero_le i)))
  have apos := zero_lt_one.trans_le hA
  let widths : Fin 3 → ℝ := ![A * L 1,A * L 1,A * L 2]
  have enlarged (i) : A*L i ≤ widths i := by
    fin_cases i
    · exact mul_le_mul_of_nonneg_left (order (by decide : (0:Fin 3) ≤ 1)) apos.le
    · exact le_rfl
    · exact le_rfl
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
  let m := (∏ i, L i) / L 0^3
  have mpos : 0 < m := div_pos (Finset.prod_pos fun i _ ↦ lpos i) (pow_pos (lpos 0) _)
  let span (z : Fin 3 → Vec K 9) := Submodule.span K (Set.range z)
  have counted := count_spans_of_many_frames (T := T) span upper mpos (by
    intro U hU
    obtain ⟨z,ind,hz,box⟩ := covers U hU
    obtain ⟨E,size,frames⟩ := shear 2 9 z L unit (fun i ↦ order (Fin.zero_le i)) ind box
    refine ⟨E,size,?_⟩
    intro w hw
    obtain ⟨iw,eq,bounds⟩ := frames w hw
    refine ⟨⟨closed w iw ((eq.trans hz) ▸ hU),fun i ↦
      ⟨(bounds i).1,fun j v ↦ ((bounds i).2 j v).trans (enlarged i)⟩⟩,eq.trans hz⟩)
  apply counted.weaken
  calc
    _ = C*L 0^2*L 1^6*L 2^8 := by
      dsimp only [m]; rw [Fin.prod_univ_three]; field_simp [(lpos 0).ne',(lpos 1).ne',(lpos 2).ne']
    _ = (C*L 0^2*L 1^2*L 2^8)*L 1^4 := by ring
    _ ≤ (C*L 0^2*L 1^2*L 2^8)*L 2^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (lpos 1).le (order (by decide : (1:Fin 3) ≤ 2)) 4) (by dsimp only [C]; positivity)
    _ = _ := by ring

/-- The three widths come from the same eight minima. The minimum in
each suffix of a dyadic box is still an upper bound for the corresponding
ordered width. Its product bound includes all six slots after the first two. -/
theorem sevenfold_threeNormalWidthCover (K : Type) [Field K] [NumberField K] {η : ℝ} (hη : 0 < η) :
    ∃ A ≥ (1:ℝ), ∀ B ≥ (1:ℝ), ∃ (m : ℕ) (L : Fin m → Fin 3 → ℝ), (m:ℝ) ≤ A*B^η ∧
      (∀ j, 1 ≤ L j 0 ∧ Monotone (L j) ∧ L j 0*L j 1*(L j 2)^6 ≤ A*B) ∧
      ∀ p : Point K 9, p.mulHeight ≤ B → ∃ j, ∀ i : Fin 3,
        pointNormalWidth p (Fin.castLE (by decide : 3 ≤ 8) i) ≤ L j i := by
  obtain ⟨A,hA,cover⟩ := shortSubspace_minimumWidthCover K 9 8 (by decide) η hη
  refine ⟨A,hA,?_⟩
  intro B hB
  obtain ⟨m,R,num,raw,fit⟩ := cover B hB
  let first := Fin.castLE (by decide : 3 ≤ 8)
  have ne (i : Fin 8) : (Finset.Ici i).Nonempty := ⟨i,Finset.mem_Ici.mpr le_rfl⟩
  let L (j : Fin m) (i : Fin 3) := (Finset.Ici (first i)).inf' (ne _) (R j)
  have upper {j i k} (h : first i ≤ k) : L j i ≤ R j k := Finset.inf'_le _ (Finset.mem_Ici.mpr h)
  have lower {j i t} (h : ∀ k, first i ≤ k → t ≤ R j k) : t ≤ L j i :=
    Finset.le_inf' _ _ (fun k hk ↦ h k (Finset.mem_Ici.mp hk))
  have unit (j i) : 1 ≤ L j i := lower (fun k _ ↦ (raw j).1 k)
  refine ⟨m,L,num,?_,?_⟩
  · intro j
    refine ⟨unit j 0,fun i k hik ↦ lower (fun l hkl ↦ upper (le_trans (show first i ≤ first k from hik) hkl)),?_⟩
    let e : Fin 8 → Fin 3 := ![0,1,2,2,2,2,2,2]
    calc
      _ = ∏ i : Fin 8, L j (e i) := by rw [Fin.prod_univ_eight]; dsimp only [e]; simp; ring
      _ ≤ ∏ i, R j i := Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (unit j (e i)))
        (fun i _ ↦ upper (by fin_cases i <;> decide : first (e i) ≤ i))
      _ ≤ _ := (raw j).2.2
  · intro p hp
    let U := coordinateAnnihilator (K ∙ p.rep)
    have rank : finrank K U = 8 := by
      have eq := coordinateAnnihilator_rank (K ∙ p.rep)
      rw [finrank_span_singleton p.rep_ne_zero] at eq
      change 1 + finrank K U = 9 at eq; omega
    obtain ⟨j,hj⟩ := fit U rank (by simpa only [U,coordinateAnnihilator_height,planeHeight_pointSpan] using hp)
    refine ⟨j,fun i ↦ lower fun k hik ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (relMinimum_mono U (Nat.add_le_add_right hik 1) (by rw [rank]; omega))
      (by norm_num : (0:ℝ) ≤ 2)).trans (hj k).2

end DimensionGrowth
