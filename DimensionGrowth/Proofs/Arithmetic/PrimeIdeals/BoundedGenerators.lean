/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.IdealDivisors
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Generators of integral ideals of bounded house, uniformly in the number field. -/

public noncomputable section
open NumberField
open scoped BigOperators

namespace DimensionGrowth

private def logDeficit {K : Type} [Field K] [NumberField K] (T : ℝ)
    (a : 𝓞 K) (v : InfinitePlace K) : ℝ := Real.log T - Real.log (v (a : K))

/-- Truncating each archimedean logarithm loses at most a unit of logarithmic
width. The nonzero integral norm bounds the sum of the deficits. -/
private theorem logDeficit_bounds {K : Type} [Field K] [NumberField K] {T : ℝ}
    {a : 𝓞 K} (hn : a ≠ 0) (ha : ∀ v : InfinitePlace K, v (a : K) ≤ T) (w : InfinitePlace K) :
    0 ≤ logDeficit T a w ∧ logDeficit T a w ≤ Module.finrank ℚ K * Real.log T := by
  have hv (v : InfinitePlace K) : 0 < v (a : K) := InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hn)
  have hnon (v : InfinitePlace K) : 0 ≤ logDeficit T a v :=
    sub_nonneg.mpr (Real.log_le_log (hv v) (ha v))
  refine ⟨hnon w, ?_⟩
  have hnrm : (1 : ℝ) ≤ (Ideal.span {a}).absNorm := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hn))
  have hp : (∏ v : InfinitePlace K, v (a : K)^v.mult) = ((Ideal.span {a}).absNorm : ℝ) := by
    rw [InfinitePlace.prod_eq_abs_norm, absNorm_span_eq_abs_fieldNorm]
  have hsum : ∑ v : InfinitePlace K, v.mult * Real.log (v (a : K)) =
      Real.log ((Ideal.span {a}).absNorm : ℝ) := by
    rw [← hp, Real.log_prod (fun v _ ↦ pow_ne_zero _ (hv v).ne')]
    simp only [Real.log_pow]
  calc
    _ ≤ (w.mult:ℝ)*logDeficit T a w :=
      le_mul_of_one_le_left (hnon w) (by exact_mod_cast InfinitePlace.mult_pos (w := w))
    _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ)*logDeficit T a v :=
      Finset.single_le_sum (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (hnon v)) (Finset.mem_univ w)
    _ = Module.finrank ℚ K * Real.log T - Real.log ((Ideal.span {a}).absNorm : ℝ) := by
      simp only [logDeficit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
        InfinitePlace.sum_mult_eq, hsum]
    _ ≤ _ := sub_le_self _ (Real.log_nonneg hnrm)

private theorem logBin_ratio {K : Type} [Field K] [NumberField K] {T : ℝ} {x y : 𝓞 K}
    (hy : y ≠ 0) (hx : x ≠ 0) (w : InfinitePlace K) (hw : w (x : K) ≤ T)
    (same : ⌊logDeficit T x w⌋₊ = ⌊logDeficit T y w⌋₊) :
    w ((x : K)/(y : K)) ≤ Real.exp 1 := by
  have hxp : 0 < w (x : K) := InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx)
  have hyp : 0 < w (y : K) := InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hy)
  have hlo := Nat.floor_le (sub_nonneg.mpr (Real.log_le_log hxp hw) : 0 ≤ logDeficit T x w)
  have hhi := Nat.lt_floor_add_one (logDeficit T y w)
  rw [← same] at hhi
  rw [map_div₀, ← Real.log_le_log_iff (div_pos hxp hyp) (Real.exp_pos _), Real.log_exp,
    Real.log_div hxp.ne' hyp.ne']
  dsimp only [logDeficit] at hlo hhi
  linarith

/-- Count generators of any one nonzero ideal with every archimedean
absolute value at most T. Both the exponent and the constant depend only
on the degree bound D. -/
theorem boundedIdealGenerators {D : ℕ} {K : Type} [Field K] [NumberField K]
    (hD : Module.finrank ℚ K ≤ D) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) {T : ℝ} (hT : 1 ≤ T) :
    CardBound {x : 𝓞 K | Ideal.span {x} = J ∧ ∀ v : InfinitePlace K, v (x : K) ≤ T}
      (((3*Real.exp 1)^D) * ((D : ℝ)*Real.log T+1)^D) := by
  classical
  let r := Module.finrank ℚ K
  let S := {x : 𝓞 K | Ideal.span {x} = J ∧ ∀ v : InfinitePlace K, v (x : K) ≤ T}
  have nonzero {x : 𝓞 K} (hx : x ∈ S) : x ≠ 0 := by
    rintro rfl
    exact hJ (by simpa using hx.1.symm)
  have smallBox := integralWidth_card K (T^r) (one_le_pow₀ hT)
  have smap : Set.MapsTo (fun x : 𝓞 K ↦ (x : K)) S {a | integralWidth a (T^r)} := fun x h ↦
    ⟨x.property, fun v ↦ pow_le_pow_left₀ (apply_nonneg ..) (h.2 v) _⟩
  have finite := Set.Finite.of_injOn smap (Subtype.val_injective.injOn) smallBox.1
  refine ⟨finite, ?_⟩
  let N := ⌊(D : ℝ)*Real.log T⌋₊+1
  let U := Fintype.piFinset (fun _ : InfinitePlace K ↦ Finset.range N)
  let bin (x : 𝓞 K) := fun v : InfinitePlace K ↦ ⌊logDeficit T x v⌋₊
  have maps (x) (hx : x ∈ finite.toFinset) : bin x ∈ U := by
    have h := finite.mem_toFinset.mp hx
    apply Fintype.mem_piFinset.mpr
    intro v
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono ((logDeficit_bounds (nonzero h) h.2 v).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (Real.log_nonneg hT))))
  have one_exp : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have narrow := integralWidth_card K ((Real.exp 1)^r) (one_le_pow₀ one_exp)
  let W := narrow.1.toFinset
  have fiber (u) : (finite.toFinset.filter (fun x ↦ bin x = u)).card ≤ W.card := by
    let F := finite.toFinset.filter (fun x ↦ bin x = u)
    change F.card ≤ W.card
    rcases F.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · simp [h]
    have mem {x} (hx : x ∈ F) : x ∈ S ∧ bin x = u :=
      ⟨finite.mem_toFinset.mp (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have hys := (mem hy).1
    have hyK := RingOfIntegers.coe_ne_zero_iff.mpr (nonzero hys)
    apply Finset.card_le_card_of_injOn (fun (x : 𝓞 K) ↦ (x : K)/(y : K))
    · intro x hx
      obtain ⟨hxs, hbin⟩ := mem hx
      have hd : y ∣ x := Ideal.span_singleton_le_span_singleton.mp
        (hxs.1.trans hys.1.symm).le
      apply narrow.1.mem_toFinset.mpr
      refine ⟨?_, fun v ↦ pow_le_pow_left₀ (apply_nonneg ..)
        (logBin_ratio (nonzero hys) (nonzero hxs) v (hxs.2 v) (congrFun (hbin.trans (mem hy).2.symm) v)) _⟩
      obtain ⟨b, rfl⟩ := hd
      change IsIntegral ℤ (((y : K)*(b : K))/(y : K))
      rw [mul_div_cancel_left₀ _ hyK]
      exact b.property
    · intro x _ z _ h
      exact Subtype.ext (div_left_inj₀ hyK |>.mp h)
  have hcard : finite.toFinset.card ≤ U.card * W.card := by
    rw [Finset.card_eq_sum_card_fiberwise maps]
    simpa using Finset.sum_le_sum (s := U) (fun u _ ↦ fiber u)
  have hplaces : Fintype.card (InfinitePlace K) ≤ D := by
    refine (le_trans ?_ hD)
    rw [← InfinitePlace.sum_mult_eq]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun (v : InfinitePlace K) _ ↦ (show 1 ≤ v.mult from InfinitePlace.mult_pos))
  have hN : (N : ℝ) ≤ D * Real.log T + 1 := by
    simpa [N] using add_le_add_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) (Real.log_nonneg hT))) 1
  have hU : (U.card : ℝ) ≤ (D*Real.log T+1)^D := by
    rw [show U.card = N ^ Fintype.card (InfinitePlace K) by simp [U, Fintype.card_piFinset]]
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg N) hN _).trans
      (pow_le_pow_right₀ (by linarith [mul_nonneg (Nat.cast_nonneg D) (Real.log_nonneg hT)]) hplaces)
  have hW : (W.card : ℝ) ≤ (3*Real.exp 1)^D := by
    rw [← Set.ncard_eq_toFinset_card _ narrow.1]
    refine narrow.2.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_right₀ (by linarith) hD
  rw [Set.ncard_eq_toFinset_card _ finite, mul_comm ((3*_)^D)]
  exact (by exact_mod_cast hcard : (finite.toFinset.card : ℝ) ≤ (U.card : ℝ)*W.card).trans
    (mul_le_mul hU hW (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hU))

end DimensionGrowth
