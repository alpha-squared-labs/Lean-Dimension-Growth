/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-! Katz, *Sums of Betti Numbers in Arbitrary Characteristic*, the
sigma–chi inequality in the proof of Theorem 7 and its application in
Theorems 10 and 11. Rows are indexed by the dimension of a section.
The numerical hypotheses express weak Lefschetz injectivity and the
absolute Euler characteristic bound for each section. -/
@[expose] public section
open Finset
namespace DimensionGrowth.BettiPhaseGraph

/-- Euler characteristic of a row of cohomology ranks vanishing above `d`. -/
def sectionEuler (h : ℕ → ℕ) (d : ℕ) : ℤ :=
  ∑ i ∈ range (d+1), (-1 : ℤ)^i * (h i : ℤ)

private def parityRanks (h : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (h 0, 0)
  | n+1 => (h (n+1) + (parityRanks h n).2, (parityRanks h n).1)

private theorem parityRanks_total (h : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (n+1), h i = (parityRanks h n).1 + (parityRanks h n).2 := by
  induction n with
  | zero => simp [parityRanks]
  | succ n ih => rw [sum_range_succ, ih]; simp only [parityRanks]; omega

private theorem parityRanks_euler (h : ℕ → ℕ) (n : ℕ) :
    sectionEuler h n = (-1 : ℤ)^n * (((parityRanks h n).1 : ℤ) - (parityRanks h n).2) := by
  induction n with
  | zero => simp [sectionEuler, parityRanks]
  | succ n ih =>
    rw [sectionEuler, sum_range_succ, ← sectionEuler, ih, pow_succ]
    simp only [parityRanks, Nat.cast_add]
    ring

private theorem parityRanks_le (h g : ℕ → ℕ) (n : ℕ) (w : ∀ i ≤ n, h i ≤ g i) :
    (parityRanks h n).1 ≤ (parityRanks g n).1 ∧ (parityRanks h n).2 ≤ (parityRanks g n).2 := by
  induction n with
  | zero => exact ⟨w 0 (by omega), le_rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i hi ↦ w i (by omega))
    exact ⟨Nat.add_le_add (w _ le_rfl) b, a⟩

private theorem topParity_le (h : ℕ → ℕ) (n : ℕ) :
    (parityRanks h n).1 ≤ (parityRanks h n).2 + (sectionEuler h n).natAbs := by
  rw [parityRanks_euler, Int.natAbs_mul, Int.natAbs_pow]
  simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  omega

/-- The total Betti rank in dimension `n` is controlled by the top
Euler characteristic and twice the absolute Euler characteristics of the
lower sections. An artificial dimension-zero row of rank one is allowed
when the last geometric section is a connected curve with rank-one coefficients. -/
theorem sectionBetti_sigmaChi (h : ℕ → ℕ → ℕ) (n : ℕ)
    (res : ∀ d < n, ∀ i ≤ d, h (d+1) i ≤ h d i) :
    ∑ i ∈ range (n+1), h n i ≤ (sectionEuler (h n) n).natAbs +
      2 * ∑ d ∈ range n, (sectionEuler (h d) d).natAbs := by
  have lower (j : ℕ) (hj : j ≤ n) :
      (parityRanks (h j) j).2 ≤ ∑ d ∈ range j, (sectionEuler (h d) d).natAbs := by
    induction j with
    | zero => simp [parityRanks]
    | succ d ih =>
      rw [sum_range_succ]
      exact ((parityRanks_le _ _ d (res d (by omega))).1.trans (topParity_le _ d)).trans
        (Nat.add_le_add_right (ih (by omega)) _)
  rw [parityRanks_total]
  have := lower n le_rfl
  have := topParity_le (h n) n
  omega

/-- The numerical factor 3 in Katz's ambient estimates for `D ≥ 2`.
All dependence on the field or coefficients is confined to the stated
restriction and Euler hypotheses. -/
theorem sectionBetti_of_eulerPowers (h : ℕ → ℕ → ℕ) (n D : ℕ) (hD : 2 ≤ D)
    (res : ∀ d < n, ∀ i ≤ d, h (d+1) i ≤ h d i)
    (euler : ∀ d ≤ n, (sectionEuler (h d) d).natAbs ≤ D^d) :
    ∑ i ∈ range (n+1), h n i ≤ 3 * D^n := by
  have geom (j : ℕ) : ∑ d ∈ range j, D^d ≤ D^j := by
    induction j with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ, pow_succ]
      have := Nat.mul_le_mul_left (D^d) hD
      omega
  have hs : ∑ d ∈ range n, (sectionEuler (h d) d).natAbs ≤ D^n :=
    (Finset.sum_le_sum (fun d hd ↦ euler d (Nat.le_of_lt (mem_range.mp hd)))).trans (geom n)
  have := sectionBetti_sigmaChi h n res
  have := euler n le_rfl
  omega

end DimensionGrowth.BettiPhaseGraph
