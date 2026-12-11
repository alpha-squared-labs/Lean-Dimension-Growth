/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationHeights

/-! A uniform bound on the number of integer nodes that lose a given
proportion of logarithmic height. This permits simultaneous
specialization for several different boundary points in the strong coefficient-height cutoff. -/

public noncomputable section
open NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

theorem polynomialTuple_heightExceptions (K : Type) [Field K] [NumberField K]
    (m d : ℕ) [NeZero m] (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ N : ℕ, ∀ T : Finset ℤ, ∃ C ≥ (1:ℝ), ∀ g : Fin m → Polynomial K,
      (∀ j, (g j).natDegree ≤ d) →
      (∀ z : Alg K, ∃ j, (g j).eval₂ (algebraMap K (Alg K)) z ≠ 0) →
      ∃ bad ⊆ T, bad.card ≤ N ∧ ∀ t ∈ T, t ∉ bad →
        Height.mulHeight (polynomialArray g d)^(1-ξ) ≤ C*Height.mulHeight (fun j ↦ (g j).eval (t:K)) := by
  obtain ⟨N,specialize⟩ := polynomialTuple_specialization_on_nodes K m d 0 ξ hξ
  refine ⟨N,fun T ↦ ?_⟩
  let subsets := T.powerset.filter (fun s ↦ N ≤ s.card)
  choose c one good using fun s : subsets ↦ specialize s.val (Finset.mem_filter.mp s.property).2
  let C := 1+∑ s, c s
  have nonneg (s : subsets) : 0 ≤ c s := zero_le_one.trans (one s)
  have bound (s : subsets) : c s ≤ C :=
    (Finset.single_le_sum (fun u _ ↦ nonneg u) (Finset.mem_univ s)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨C,le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ nonneg s),?_⟩
  intro g deg free
  let H := Height.mulHeight (polynomialArray g d)^(1-ξ)
  let V (t : ℤ) := Height.mulHeight (fun j ↦ (g j).eval (t:K))
  let bad := T.filter (fun t ↦ ¬ H ≤ C*V t)
  have sub : bad ⊆ T := Finset.filter_subset .. 
  refine ⟨bad,sub,?_,fun t ht outside ↦ by_contra (fun h ↦ outside (Finset.mem_filter.mpr ⟨ht,h⟩))⟩
  by_contra! many
  let s : subsets := ⟨bad,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,many.le⟩⟩
  obtain ⟨t,member,_,high⟩ := good s g deg free ∅ (by simp)
  exact (Finset.mem_filter.mp (show t ∈ bad from member)).2 (high.trans
    (mul_le_mul_of_nonneg_right (bound s) (Height.mulHeight_pos _).le))

end DimensionGrowth
