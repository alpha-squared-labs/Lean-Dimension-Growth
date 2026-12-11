/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Sequences

/-! The simultaneous choice of extension degrees in the nine-variable fourth-moment argument. The top
eigenvalues of End(L) have positive multiplicities in even degree. All
signed contributions of strictly smaller modulus vanish after normalization. -/

public noncomputable section
open Filter
open scoped Topology BigOperators
namespace DimensionGrowth

/-- Simultaneous recurrence of any finite collection of unit eigenvalues
along an unbounded sequence of nonnegative integer powers. -/
theorem unitFrobenius_powers_return {U : Type*} [Fintype U] (u : U → Circle) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ Tendsto (fun n ↦ u^(j n)) atTop (𝓝 1) := by
  obtain ⟨z,f,mono,converges⟩ := CompactSpace.tendsto_subseq (fun m : ℕ ↦ u^m)
  let t (n : ℕ) := f n+n+1
  let j (n : ℕ) := f (t n)-f n
  have step (n) : n ≤ t n := by dsimp [t]; omega
  have far : Tendsto t atTop atTop := tendsto_atTop_mono step tendsto_id
  have big (n) : n ≤ j n := by
    have le := mono.id_le (t n)
    dsimp [t,j] at *
    omega
  refine ⟨j,tendsto_atTop_mono big tendsto_id,?_⟩
  have power (n) : u^(j n) = u^(f (t n))*(u^(f n))⁻¹ := pow_sub u (mono.monotone (step n))
  simpa only [power,Function.comp_apply,mul_inv_cancel] using (converges.comp far).mul converges.inv

/-- There are arbitrarily large extension degrees at which the real part
of the normalized End(L) trace is at least 1/2. One positive-rank
unit eigenspace suffices, even with arbitrary signed lower-degree terms. -/
theorem normalizedFrobeniusTrace_cofinal {U V : Type*} [Fintype U] [Nonempty U] [Fintype V]
    (u : U → Circle) (v c : V → ℂ) (small : ∀ y, ‖v y‖ < 1) (N : ℕ) :
    ∃ j ≥ N, (1/2:ℝ) ≤ ((∑ x, (u x:ℂ)^j)+∑ y, c y*(v y)^j).re := by
  obtain ⟨j,far,recurrence⟩ := unitFrobenius_powers_return u
  have unit (x : U) : Tendsto (fun n ↦ (u x:ℂ)^(j n)) atTop (𝓝 1) := by
    exact (continuous_subtypeVal.tendsto (1:Circle)).comp ((tendsto_pi_nhds.mp recurrence) x)
  have rest (y : V) : Tendsto (fun n ↦ c y*(v y)^(j n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c y)).mul ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small y)).comp far)
  have sumU : Tendsto (fun n ↦ ∑ x, (u x:ℂ)^(j n)) atTop (𝓝 (Fintype.card U:ℂ)) := by
    simpa using tendsto_finsetSum (s := Finset.univ) (fun x _ ↦ unit x)
  have sumV : Tendsto (fun n ↦ ∑ y, c y*(v y)^(j n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ) (fun y _ ↦ rest y)
  have lim : Tendsto (fun n ↦ ((∑ x, (u x:ℂ)^(j n))+∑ y, c y*(v y)^(j n)).re)
      atTop (𝓝 (Fintype.card U:ℝ)) := by
    simpa only [Function.comp_def,add_zero,Complex.natCast_re] using
      Complex.continuous_re.continuousAt.tendsto.comp (sumU.add sumV)
  have positive : (1/2:ℝ) < Fintype.card U := by
    have one : 1 ≤ (Fintype.card U:ℝ) := by exact_mod_cast Fintype.card_pos (α := U)
    linarith
  obtain ⟨n,hN,lower⟩ := ((far.eventually_ge_atTop N).and (lim.eventually_const_lt positive)).exists
  exact ⟨j n,hN,lower.le⟩

/-- Given the pure-trace identity with the End(L) cohomology and its
normalized eigenvalues, the second-moment lower bound required to
detect the stratum follows along arbitrarily large extension degrees. -/
theorem pureTrace_secondMoment_cofinal {U V : Type*} [Fintype U] [Nonempty U] [Fintype V]
    {α : ℕ → Type*} (s : (j : ℕ) → Finset (α j)) (trace : (j : ℕ) → α j → ℂ)
    (u : U → Circle) (v c : V → ℂ) (small : ∀ y, ‖v y‖ < 1) (q : ℝ) (hq : 0 < q) (a i : ℕ)
    (formula : ∀ j, 0 < j → ∑ z ∈ s j, ‖trace j z‖^2 = (q^j)^(a+i)*
      ((∑ x, (u x:ℂ)^j)+∑ y, c y*(v y)^j).re) (N : ℕ) :
    ∃ j ≥ N, (1/2:ℝ)*(q^j)^(a+i) ≤ ∑ z ∈ s j, ‖trace j z‖^2 := by
  obtain ⟨j,far,lower⟩ := normalizedFrobeniusTrace_cofinal u v c small (max N 1)
  refine ⟨j,(le_max_left ..).trans far,?_⟩
  rw [formula j ((le_max_right ..).trans far),mul_comm (1/2:ℝ)]
  exact mul_le_mul_of_nonneg_left lower (by positivity)

end DimensionGrowth
