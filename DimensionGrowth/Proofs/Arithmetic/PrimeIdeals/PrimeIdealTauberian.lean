/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.PrimeIdealMertens
public import Mathlib.NumberTheory.LSeries.WienerIkehara

/-! Pass from boundary values of the prime-ideal Dirichlet series to a lower bound for the number
of prime ideals in a closed dyadic norm interval. -/

public noncomputable section
open NumberField Finset Filter
open scoped BigOperators Topology
namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

/-- Coefficient of the series over nonzero prime ideals with weight
`log N𝔭`. Distinct primes with the same norm contribute separately. -/
@[expose] def primeIdealLogCoeff (n : ℕ) : ℝ :=
  ∑ P ∈ (primesUpTo_finite K n).toFinset.filter (fun P ↦ P.absNorm = n), Real.log P.absNorm

theorem primeIdealLogCoeff_nonneg (n : ℕ) : 0 ≤ primeIdealLogCoeff K n := by
  apply sum_nonneg
  intro P hP
  obtain ⟨nz, prime, _⟩ := (primesUpTo_finite K n).mem_toFinset.mp (mem_filter.mp hP).1
  have hn : 1 ≤ P.absNorm := (by decide : 1 ≤ 2).trans (primeIdeal_two_le_norm K nz prime)
  exact Real.log_nonneg (by exact_mod_cast hn)

theorem primeIdealLogCoeff_sum_mul {x : ℝ} (hx : 0 ≤ x) (w : ℕ → ℝ) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, primeIdealLogCoeff K n * w n =
      ∑ P ∈ (primesUpTo_finite K x).toFinset, Real.log P.absNorm * w P.absNorm := by
  classical
  let S := (primesUpTo_finite K x).toFinset
  have maps (P) (hP : P ∈ S) : P.absNorm ∈ Icc 0 ⌊x⌋₊ :=
    mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ((primesUpTo_finite K x).mem_toFinset.mp hP).2.2⟩
  rw [← sum_fiberwise_of_maps_to maps (fun P ↦ Real.log P.absNorm * w P.absNorm)]
  apply sum_congr rfl
  intro n hn
  rw [primeIdealLogCoeff, sum_mul]
  apply sum_congr _ (fun P hp ↦ by rw [(mem_filter.mp hp).2])
  ext P
  simp only [mem_filter, S, Set.Finite.mem_toFinset, primesUpTo, Set.mem_ofPred_eq]
  have le : (n:ℝ) ≤ x := (Nat.le_floor_iff hx).mp (mem_Icc.mp hn).2
  exact ⟨fun ⟨⟨nz, pr, _⟩, eq⟩ ↦ ⟨⟨nz, pr, eq ▸ le⟩, eq⟩,
    fun ⟨⟨nz, pr, _⟩, eq⟩ ↦ ⟨⟨nz, pr, eq ▸ le_rfl⟩, eq⟩⟩

theorem primeIdealLogCoeff_sum {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, primeIdealLogCoeff K n =
      ∑ P ∈ (primesUpTo_finite K x).toFinset, Real.log P.absNorm := by
  simpa using primeIdealLogCoeff_sum_mul K hx (fun _ ↦ 1)

private theorem primeLog_sum_le_powers (x : ℝ) :
    ∑ P ∈ (primesUpTo_finite K x).toFinset, Real.log P.absNorm ≤
      ∑ a ∈ primeIdealPowersUpTo K x, Real.log a.1.absNorm := by
  classical
  rw [primeIdealPowersUpTo, sum_sigma]
  apply sum_le_sum
  intro P hP
  obtain ⟨nz,prime,cut⟩ := (primesUpTo_finite K x).mem_toFinset.mp hP
  have hn : 1 ≤ P.absNorm := (by decide : 1 ≤ 2).trans (primeIdeal_two_le_norm K nz prime)
  have h1 : 1 ≤ Nat.log P.absNorm ⌊x⌋₊ := Nat.le_log_of_pow_le (primeIdeal_two_le_norm K nz prime)
    (by simpa using Nat.le_floor cut)
  exact single_le_sum (f := fun _ ↦ Real.log (P.absNorm : ℝ))
    (fun _ _ ↦ Real.log_nonneg (by exact_mod_cast hn)) (mem_Icc.mpr ⟨le_rfl,h1⟩)

/-- A linear weighted count immediately gives a positive proportion of
primes in every closed dyad, with endpoints handled at the same norm. -/
theorem primeDyad_lower_of_logSum
    (asymp : Tendsto (fun x : ℝ ↦ (∑ P ∈ (primesUpTo_finite K x).toFinset, Real.log P.absNorm)/x)
      atTop (𝓝 1)) :
    ∀ᶠ x : ℝ in atTop, (1/8:ℝ)*x/Real.log x ≤ (primeDyad K x).ncard := by
  classical
  let S (t : ℝ) := (primesUpTo_finite K t).toFinset
  let θ (t : ℝ) := ∑ P ∈ S t, Real.log P.absNorm
  have approx : ∀ᶠ x : ℝ in atTop, (3/4:ℝ)*x ≤ θ x ∧ θ x ≤ (5/4:ℝ)*x := by
    filter_upwards [asymp.eventually (Ioo_mem_nhds (by norm_num : (3/4:ℝ) < 1)
      (by norm_num : (1:ℝ) < 5/4)), eventually_gt_atTop (0:ℝ)] with x h hx
    obtain ⟨hl, hr⟩ := h
    exact ⟨((lt_div_iff₀ hx).mp hl).le, ((div_lt_iff₀ hx).mp hr).le⟩
  have hd : Tendsto (fun x : ℝ ↦ 2*x) atTop atTop := tendsto_id.const_mul_atTop zero_lt_two
  filter_upwards [approx, hd.eventually approx, eventually_ge_atTop (2:ℝ)] with x h h2 hx
  let T := (primeDyad_finite K x).toFinset
  have inc : S x ⊆ S (2*x) := by
    intro P hP
    obtain ⟨nz, pr, le⟩ := (primesUpTo_finite K x).mem_toFinset.mp hP
    exact (primesUpTo_finite K _).mem_toFinset.mpr ⟨nz, pr, le.trans (by linarith)⟩
  have subset : S (2*x) \ S x ⊆ T := by
    intro P hP
    obtain ⟨hP, miss⟩ := mem_sdiff.mp hP
    obtain ⟨nz,pr,le⟩ := (primesUpTo_finite K _).mem_toFinset.mp hP
    have above : x < (P.absNorm:ℝ) := lt_of_not_ge (fun h ↦
      miss ((primesUpTo_finite K x).mem_toFinset.mpr ⟨nz,pr,h⟩))
    exact (primeDyad_finite K x).mem_toFinset.mpr ⟨nz,pr,above.le,le⟩
  have diff : θ (2*x)-θ x ≤ (T.card:ℝ)*Real.log (2*x) := by
    rw [show θ (2*x)-θ x = ∑ P ∈ S (2*x) \ S x, Real.log P.absNorm from
      (sum_sdiff_eq_sub inc).symm]
    calc _ ≤ ∑ _P ∈ S (2*x) \ S x, Real.log (2*x) := by
              apply sum_le_sum
              intro P hP
              obtain ⟨nz, pr, _, le⟩ := (primeDyad_finite K x).mem_toFinset.mp (subset hP)
              exact Real.log_le_log (by exact_mod_cast (zero_lt_two.trans_le (primeIdeal_two_le_norm K nz pr))) le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card subset)) (Real.log_nonneg (by linarith))
  have logBound : Real.log (2*x) ≤ 2*Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log zero_lt_two hx]
  rw [Set.ncard_eq_toFinset_card _ (primeDyad_finite K x)]
  apply (div_le_iff₀ (Real.log_pos (by linarith))).mpr
  change _ ≤ (T.card:ℝ)*Real.log x
  nlinarith only [h.2, h2.1, diff, mul_le_mul_of_nonneg_left logBound (Nat.cast_nonneg T.card)]

/-- The Tauberian input remaining for the dyadic lower bound. The linear
growth and positivity hypotheses of Wiener–Ikehara are both proved here. -/
theorem primeDyad_lower_of_analyticBoundary (G : ℂ → ℂ)
    (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (agree : Set.EqOn G (fun s : ℂ ↦ LSeries (fun n ↦ (primeIdealLogCoeff K n : ℂ)) s - 1/(s-1))
      {s : ℂ | 1 < s.re}) :
    ∀ᶠ x : ℝ in atTop, (1/8:ℝ)*x/Real.log x ≤ (primeDyad K x).ncard := by
  let D := (Module.finrank ℤ (𝓞 K) : ℝ)*(Real.log 4+4)
  have tauber : IsWienerIkehara (primeIdealLogCoeff K) D 1 G := by
    refine ⟨primeIdealLogCoeff_nonneg K, fun n ↦ ?_, hG, ?_⟩
    · rcases n with _ | n
      · simp
      have incl : range (n+1) ⊆ Icc 0 (n+1) := fun i hi ↦ mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hi).le⟩
      calc _ ≤ ∑ i ∈ Icc 0 (n+1), primeIdealLogCoeff K i :=
               sum_le_sum_of_subset_of_nonneg incl (fun i _ _ ↦ primeIdealLogCoeff_nonneg K i)
        _ = _ := by simpa only [Nat.floor_natCast] using primeIdealLogCoeff_sum K (Nat.cast_nonneg (n+1))
        _ ≤ _ := primeLog_sum_le_powers K _
        _ ≤ _ := (primeIdealPowers_chebyshev K (show 1 ≤ ((n+1 : ℕ):ℝ) by exact_mod_cast Nat.le_add_left 1 n)).trans_eq
          (mul_assoc ..).symm
    · simpa using agree
  apply primeDyad_lower_of_logSum K
  refine (WienerIkehara.tendsto_sum_div tauber).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [primeIdealLogCoeff_sum K hx]

end DimensionGrowth
