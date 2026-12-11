/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTraceFlag

/-! Choosing one good hyperplane at each positive-dimensional step suffices.
The cohomology in each row is that of the chosen section. -/
public section
namespace DimensionGrowth.BettiPhaseGraph

private theorem exists_section_rows {S : ℕ → Type*} (rank : (d : ℕ) → S d → ℕ → ℕ)
    (cut : ∀ d, 0 < d → ∀ s : S (d+1), ∃ t : S d, ∀ i ≤ d, rank (d+1) s i ≤ rank d t i)
    (N : ℕ) (pos : 0 < N) (s : S N) :
    ∃ r : ℕ → ℕ → ℕ, r N = rank N s ∧
      (∀ d, 0 < d → d ≤ N → ∃ t : S d, r d = rank d t) ∧
      ∀ d, 0 < d → d < N → ∀ i ≤ d, r (d+1) i ≤ r d i := by
  induction N with
  | zero => omega
  | succ d ih =>
    by_cases z : d = 0
    · subst d
      refine ⟨fun _ ↦ rank 1 s,rfl,?_,?_⟩
      · intro j hj le
        obtain rfl : j = 1 := by omega
        exact ⟨s,rfl⟩
      · intro j hj lt
        omega
    · have hd : 0 < d := Nat.pos_of_ne_zero z
      obtain ⟨t,restriction⟩ := cut d hd s
      obtain ⟨r,top,witness,previous⟩ := ih hd t
      let R := Function.update r (d+1) (rank (d+1) s)
      have agree (j : ℕ) (le : j ≤ d) : R j = r j :=
        Function.update_of_ne (by omega) _ _
      have last : R (d+1) = rank (d+1) s := Function.update_self ..
      refine ⟨R,last,?_,?_⟩
      · intro j hj le
        by_cases eq : j = d+1
        · subst j
          exact ⟨s,last⟩
        · obtain ⟨v,hv⟩ := witness j hj (by omega)
          exact ⟨v,(agree j (by omega)).trans hv⟩
      · intro j hj lt i le
        by_cases eq : j = d
        · subst j
          rw [last,agree d le_rfl,top]
          exact restriction i le
        · rw [agree (j+1) (by omega),agree j (by omega)]
          exact previous j hj (by omega) i le

theorem sectionCompactSum_of_successiveRestrictions {S : ℕ → Type*}
    (rank : (d : ℕ) → S d → ℕ → ℕ) (B : ℕ) (base : 2 ≤ B)
    (curve : ∀ s : S 1, rank 1 s 0 ≤ 1)
    (cut : ∀ d, 0 < d → ∀ s : S (d+1), ∃ t : S d, ∀ i ≤ d, rank (d+1) s i ≤ rank d t i)
    (bounds : ∀ d, 0 < d → ∀ s : S d, (sectionEuler (rank d s) d).natAbs ≤ B^d)
    (N : ℕ) (pos : 0 < N) (s : S N) (compact : ℤ → ℕ)
    (amplitude : ∀ q : ℤ, q < N ∨ 2*(N:ℤ) < q → compact q = 0)
    (top : ∀ i ≤ N, compact (2*(N:ℤ)-i) = rank N s i) (ds : Finset ℤ) :
    ∑ q ∈ ds, compact q ≤ 3*B^N := by
  obtain ⟨r,hr,chosen,restriction⟩ := exists_section_rows rank cut N pos s
  apply sectionCompactSum_of_eulerBounds N B r compact base pos amplitude (hr ▸ top) _ restriction _ ds
  · obtain ⟨t,ht⟩ := chosen 1 (by decide) pos
    rw [ht]
    exact curve t
  · intro d hd le
    obtain ⟨t,ht⟩ := chosen d hd le
    rw [ht]
    exact bounds d hd t

end DimensionGrowth.BettiPhaseGraph
