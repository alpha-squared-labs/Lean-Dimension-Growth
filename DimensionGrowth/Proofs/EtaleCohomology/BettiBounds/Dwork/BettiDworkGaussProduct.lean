/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.PowerSeries.GaussNorm
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic

/-! The Gauss norm on a closed disc is multiplicative for convergent
series of constant term one. Rescaling the variable puts the radius in
the coefficients. A least maximizing index detects the product norm. -/
@[expose] public noncomputable section
open Finset Filter PowerSeries IsUltrametricDist
open scoped Classical Topology
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [NormedField K] [IsUltrametricDist K]

def DworkGaussValue (F : PowerSeries K) (x : ℝ) : Prop :=
  0<x ∧ (∀ n,‖coeff n F‖≤x) ∧ ∃ n,‖coeff n F‖=x

omit [IsUltrametricDist K] in
theorem DworkGaussValue.norm {F : PowerSeries K} {x : ℝ} (h : DworkGaussValue F x) :
    gaussNorm (‖·‖ : K → ℝ) 1 F=x := by
  obtain ⟨_,ub,i,eqn⟩ := h
  rw [gaussNorm_eq]
  simp only [one_pow,mul_one]
  apply le_antisymm (ciSup_le ub)
  rw [←eqn]
  exact le_ciSup ⟨x,by rintro _ ⟨j,rfl⟩; exact ub j⟩ i

omit [IsUltrametricDist K] in
theorem dworkGaussValue_exists {F : PowerSeries K} (one : constantCoeff F=1)
    (zero : Tendsto (fun n ↦ ‖coeff n F‖) atTop (𝓝 0)) : ∃ x,DworkGaussValue F x := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp (zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨i,_,hi⟩ := (range (N+1)).exists_max_image (fun n ↦ ‖coeff n F‖) (by simp)
  have low : 1≤‖coeff i F‖ := by
    simpa [coeff_zero_eq_constantCoeff,one] using hi 0 (by simp)
  exact ⟨_,lt_of_lt_of_le zero_lt_one low,fun n ↦ by
    by_cases h : n∈range (N+1)
    · exact hi n h
    · exact (hn n (by simp at h; omega)).le.trans low, i,rfl⟩

omit [IsUltrametricDist K] in
private theorem leastPeak {F : PowerSeries K} {x : ℝ} (h : DworkGaussValue F x) :
    ∃ i,‖coeff i F‖=x ∧ ∀ n < i,‖coeff n F‖<x := by
  classical
  exact ⟨Nat.find h.2.2,Nat.find_spec h.2.2,fun n hn ↦ lt_of_le_of_ne (h.2.1 n) (Nat.find_min h.2.2 hn)⟩

theorem DworkGaussValue.mul {F G : PowerSeries K} {x y : ℝ} (f : DworkGaussValue F x)
    (g : DworkGaussValue G y) : DworkGaussValue (F*G) (x*y) := by
  obtain ⟨i,hi,early⟩ := leastPeak f
  obtain ⟨j,hj,early'⟩ := leastPeak g
  refine ⟨mul_pos f.1 g.1,?_,i+j,?_⟩
  · intro n
    rw [coeff_mul]
    apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg f.1.le g.1.le)
    intro a _
    rw [norm_mul]
    exact mul_le_mul (f.2.1 _) (g.2.1 _) (norm_nonneg _) f.1.le
  · rw [coeff_mul]
    let term (a : ℕ×ℕ) := coeff a.1 F*coeff a.2 G
    have maximal (a : ℕ×ℕ) (ha : a∈antidiagonal (i+j)) (ne : a≠(i,j)) : ‖term a‖<‖term (i,j)‖ := by
      have tot := mem_antidiagonal.mp ha
      simp only [term,norm_mul,hi,hj]
      by_cases lt : a.1 < i
      · exact (mul_le_mul_of_nonneg_left (g.2.1 a.2) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right (early _ lt) g.1)
      · have other : a.2 < j := by by_contra! no; apply ne; exact Prod.ext (by omega) (by omega)
        exact (mul_le_mul_of_nonneg_right (f.2.1 a.1) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left (early' _ other) f.1)
    exact (isNonarchimedean_norm.apply_sum_eq_of_lt (k:=(i,j)) term norm_neg (mem_antidiagonal.mpr rfl) maximal).trans
      (by simp [term,norm_mul,hi,hj])

end DimensionGrowth.BettiPhaseGraph
