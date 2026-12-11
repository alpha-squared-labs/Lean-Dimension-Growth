/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Adding row estimates on a common rational parameter grid. -/

public noncomputable section
namespace DimensionGrowth

theorem codimAtLeast_union {K : Type} [Field K] {n j : ℕ} {S T : Set (Vec K n)}
    (s : codimAtLeast S j) (t : codimAtLeast T j) : codimAtLeast (S ∪ T) j := by
  rcases s with empty | ⟨le,ds⟩
  · simpa [empty] using t
  rcases t with empty | ⟨_,dt⟩
  · rw [empty,Set.union_empty]
    exact Or.inr ⟨le,ds⟩
  exact Or.inr ⟨le,affineDim_le_of_dimAtMost (dimAtMost_union
    (dimAtMost_of_affineDim_le _ ds) (dimAtMost_of_affineDim_le _ dt))⟩

/-- If two estimates use different algebraic strata, it suffices to
choose the stratum of the larger exponent at each point. Equal pairs
in the two tables use the union of their algebraic supports. -/
theorem rows_add {k : Type} [Field k] [Fintype k] {n b d : ℕ} {A B : List (ℝ × ℕ)}
    {G H : Vec k n → ℂ} {C D : ℝ} (c : 0 ≤ C) (e : 0 ≤ D)
    (first : rows G A b C) (second : rows H B d D) :
    rows (fun x ↦ G x+H x) (A++B) (b+d) (C+D) := by
  classical
  obtain ⟨S,cs,coverA⟩ := first
  obtain ⟨T,ct,coverB⟩ := second
  let Z (a : ℝ × ℕ) := if a ∈ A then if a ∈ B then S a ∪ T a else S a else T a
  refine ⟨Z,?_,?_⟩
  · intro a mem
    by_cases onA : a ∈ A
    · obtain ⟨s,sd⟩ := cs a onA
      by_cases onB : a ∈ B
      · obtain ⟨t,td⟩ := ct a onB
        simpa [Z,onA,onB] using And.intro (complexity_union_add s t) (codimAtLeast_union sd td)
      · simpa [Z,onA,onB] using And.intro (s.enlarge (by omega : b≤b+d)) sd
    · obtain ⟨t,td⟩ := ct a ((List.mem_append.mp mem).resolve_left onA)
      simpa [Z,onA] using And.intro (t.enlarge (by omega : d≤b+d)) td
  · intro x
    obtain ⟨a,ha,sa,aa⟩ := coverA x
    obtain ⟨t,ht,st,tt⟩ := coverB x
    have one : 1 ≤ residueSize k := by
      change 1 ≤ (Fintype.card k:ℝ)
      exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos)
    by_cases order : a.1 ≤ t.1
    · refine ⟨t,List.mem_append.mpr (Or.inr ht),?_,?_⟩
      · by_cases inA : t ∈ A
        · exact (show Z t=S t ∪ T t by simp [Z,inA,ht]) ▸ Or.inr st
        · exact (show Z t=T t by simp [Z,inA]) ▸ st
      · rw [add_mul]
        exact (norm_add_le ..).trans (add_le_add (aa.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one order) c)) tt)
    · refine ⟨a,List.mem_append.mpr (Or.inl ha),?_,?_⟩
      · by_cases inB : a ∈ B
        · exact (show Z a=S a ∪ T a by simp [Z,ha,inB]) ▸ Or.inl sa
        · exact (show Z a=S a by simp [Z,ha,inB]) ▸ sa
      · rw [add_mul]
        exact (norm_add_le ..).trans (add_le_add aa (tt.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one (le_of_not_ge order)) e)))

end DimensionGrowth
