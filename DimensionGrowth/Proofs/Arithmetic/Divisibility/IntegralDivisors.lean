/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.BoundedGenerators
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The element-divisor estimate for the nonzero fibres of a quadric. -/

public noncomputable section
open NumberField
open scoped BigOperators

namespace DimensionGrowth

/-- In all fields of degree at most D, the elements of house at most T
dividing a nonzero integer of absolute norm at most T^A cost O(T^ε). The
constant is selected before the field, the integer and T. -/
theorem boundedElementDivisors (D A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ a : 𝓞 K, a ≠ 0 → ∀ T : ℝ, 2 ≤ T → ((Ideal.span {a}).absNorm : ℝ) ≤ T^A →
        CardBound {x : 𝓞 K | x ∣ a ∧ ∀ v : InfinitePlace K, v (x : K) ≤ T} (C*T^ε) := by
  classical
  let η := (ε/2)/((A:ℝ)+1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨c, hc, ideals⟩ := idealDivisors_bound D hη
  obtain ⟨L, hL, logs⟩ := logPower_height_bound D (half_pos hε)
  let c₁ := (3*Real.exp 1)^D * ((D:ℝ)+1)^D
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c*c₁*L, by positivity, ?_⟩
  intro K _ _ hD a ha T hT hnorm
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 < T := by linarith
  let I := Ideal.span {a}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  obtain ⟨fi, ni⟩ := ideals K hD I hI
  let S := {x : 𝓞 K | x ∣ a ∧ ∀ v : InfinitePlace K, v (x : K) ≤ T}
  have smap : Set.MapsTo (fun x : 𝓞 K ↦ (x : K)) S
      {z | integralWidth z (T^(Module.finrank ℚ K))} := fun x h ↦
    ⟨x.property, fun v ↦ pow_le_pow_left₀ (apply_nonneg ..) (h.2 v) _⟩
  have fs := Set.Finite.of_injOn smap Subtype.val_injective.injOn
    (integralWidth_card K _ (one_le_pow₀ hT₁)).1
  let G (x : 𝓞 K) := Ideal.span {x}
  have maps (x) (hx : x ∈ fs.toFinset) : G x ∈ fi.toFinset :=
    fi.mem_toFinset.mpr (Ideal.dvd_iff_le.mpr
      (Ideal.span_singleton_le_span_singleton.mpr (fs.mem_toFinset.mp hx).1))
  have hfiber (J) (hJ : J ∈ fi.toFinset) :
      ((fs.toFinset.filter (fun x ↦ G x = J)).card : ℝ) ≤
        (3*Real.exp 1)^D * ((D:ℝ)*Real.log T + 1)^D := by
    have hJ' : J ≠ ⊥ := by
      intro e
      have hd : J ∣ I := fi.mem_toFinset.mp hJ
      rw [e, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
      exact hI hd
    have gen := boundedIdealGenerators hD hJ' hT₁
    refine (Nat.cast_le.mpr (Finset.card_le_card (t := gen.1.toFinset) ?_)).trans ?_
    · intro x hx
      obtain ⟨hx, heq⟩ := Finset.mem_filter.mp hx
      exact gen.1.mem_toFinset.mpr ⟨heq, (fs.mem_toFinset.mp hx).2⟩
    · simpa only [← Set.ncard_eq_toFinset_card _ gen.1] using gen.2
  have count : (S.ncard : ℝ) ≤ (({J : Ideal (𝓞 K) | J ∣ I}.ncard : ℕ) : ℝ) *
      ((3*Real.exp 1)^D * ((D:ℝ)*Real.log T + 1)^D) := by
    rw [Set.ncard_eq_toFinset_card _ fs, Finset.card_eq_sum_card_fiberwise maps, Nat.cast_sum,
      Set.ncard_eq_toFinset_card _ fi]
    simpa using Finset.sum_le_sum (s := fi.toFinset) hfiber
  have hlogT : 1 ≤ Real.log (3*T) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hg : (3*Real.exp 1)^D * ((D:ℝ)*Real.log T + 1)^D ≤ c₁*(L*T^(ε/2)) := by
    have hlog := Real.log_le_log hT₀ (by linarith : T ≤ 3*T)
    calc
      _ ≤ (3*Real.exp 1)^D * (((D:ℝ)+1)*Real.log (3*T))^D := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by linarith [mul_nonneg (Nat.cast_nonneg D) (Real.log_nonneg hT₁)])
        rw [add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) hlogT
      _ = c₁*(Real.log (3*T))^D := by simp only [c₁, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (logs T hT) hc₁.le
  have exponent : (A:ℝ)*η ≤ ε/2 := by
    calc
      _ ≤ ((A:ℝ)+1)*η := by linarith
      _ = _ := by dsimp [η]; field_simp
  have hnI : ((I.absNorm : ℝ)^η) ≤ T^(ε/2) := by
    calc
      _ ≤ (T^A)^η := Real.rpow_le_rpow (Nat.cast_nonneg _) hnorm hη.le
      _ = T^((A:ℝ)*η) := (Real.rpow_natCast_mul hT₀.le ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT₁ exponent
  refine ⟨fs, count.trans ?_⟩
  calc
    _ ≤ (c*T^(ε/2))*(c₁*(L*T^(ε/2))) := mul_le_mul
      (ni.trans (mul_le_mul_of_nonneg_left hnI hc.le)) hg
      (mul_nonneg (by positivity) (pow_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg D) (Real.log_nonneg hT₁)]) _))
      (by positivity)
    _ = _ := by
      rw [show T^ε = T^(ε/2)*T^(ε/2) by rw [← Real.rpow_add hT₀]; ring_nf]
      ring

end DimensionGrowth
