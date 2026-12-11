/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.DependencyTypes
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveDimension
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Uniform constants in the projective reductions of the height and projection reductions, the
short-section counts for cubic fivefolds and sixfolds and the dimension-growth proof. -/

public noncomputable section
namespace DimensionGrowth
open MvPolynomial

theorem CardBound.weaken {α : Type*} {S : Set α} {a b : ℝ} (h : CardBound S a) (hab : a ≤ b) :
    CardBound S b := ⟨h.1, h.2.trans hab⟩

/-- A change of coefficient field reflects irreducibility of a polynomial
which is irreducible after that change. -/
theorem irreducible_of_geometric {k : Type*} [Field k] {n : ℕ} {F : Poly k n}
    (h : Irreducible (geometric F)) : Irreducible F := by
  let ι := algebraMap k (Alg k)
  let φ := MvPolynomial.map (σ := Fin n) ι
  have reflect (f : Poly k n) (hu : IsUnit (φ f)) : IsUnit f := by
    obtain ⟨hc, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
    apply isUnit_iff_totalDegree_of_isReduced.mpr
    constructor
    · simpa only [φ, coeff_map, isUnit_iff_ne_zero, ne_eq, map_eq_zero] using hc
    · simpa only [φ, totalDegree, support_map_of_injective _ ι.injective] using hd
  refine ⟨fun hu ↦ h.not_isUnit (hu.map φ), ?_⟩
  rintro a b rfl
  exact (h.isUnit_or_isUnit (map_mul φ a b)).imp (reflect a) (reflect b)

theorem geoForm.irreducible {k : Type*} [Field k] {n δ : ℕ} {F : Poly k n}
    (h : geoForm δ F) : Irreducible F := irreducible_of_geometric h.2

theorem effective_le_variables {k : Type*} [Field k] {n : ℕ} (F : Poly k n) : effective F ≤ n := by
  simpa only [Fintype.card_fin, effective, Set.finrank] using
    finrank_range_le_card (R := k) (fun i ↦ pderiv i F)

/-- Absorption on the entire relative-height interval, with the constant
chosen before the height. -/
theorem logPower_height_bound (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ B : ℝ, 2 ≤ B → (Real.log (3*B))^κ ≤ L*B^ε := by
  let a := ε / ((κ : ℝ)+1)
  have ha : 0 < a := div_pos hε (by positivity)
  refine ⟨((3:ℝ)^a / a)^κ, pow_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) ha) _, ?_⟩
  intro B hB
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 ≤ B := zero_le_one.trans h1
  have hlog := Real.log_le_rpow_div (x := 3*B) (by positivity) ha
  rw [Real.mul_rpow (by norm_num) h0, mul_div_right_comm] at hlog
  have hexp : a*(κ:ℝ) ≤ ε := by
    calc
      _ ≤ a*((κ:ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = ε := div_mul_cancel₀ _ (by positivity : (κ:ℝ)+1 ≠ 0)
  refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog κ).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast h0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hexp)
    (pow_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) ha.le) _)

variable {K : Type} [Field K] [NumberField K] {N n δ : ℕ} {ε : ℝ}

theorem varietyEstimate.monoFamily {p q : ℕ → Prop} (h : varietyEstimate K N δ p ε)
    (hq : ∀ d, q d → p d) : varietyEstimate K N δ q ε := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun I d hi hd hq' ↦ h I d hi hd (hq d hq')⟩

theorem varietyEstimate.union {p q : ℕ → Prop} (hp : varietyEstimate K N δ p ε)
    (hq : varietyEstimate K N δ q ε) : varietyEstimate K N δ (fun d ↦ p d ∨ q d) ε := by
  obtain ⟨A, hA, h⟩ := hp
  obtain ⟨D, _, h'⟩ := hq
  refine ⟨max A D, lt_max_of_lt_left hA, ?_⟩
  intro I d hi hd hpq B hB
  rcases hpq with hp | hq
  · exact (h I d hi hd hp B hB).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · exact (h' I d hi hd hq B hB).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem varietyEstimate.raiseExponent {p : ℕ → Prop} {η : ℝ} (h : varietyEstimate K N δ p η)
    (he : η ≤ ε) : varietyEstimate K N δ p ε := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun I d hi hd hp B hB ↦ (h I d hi hd hp B hB).weaken
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC.le)⟩

theorem withEpsilon.monoFamily {P Q : Family K n} (h : withEpsilon K n P)
    (hq : ∀ F B, geoForm 3 F → Q F B → P F B) : withEpsilon K n Q := by
  intro η hη
  obtain ⟨C, hC, h⟩ := h η hη
  exact ⟨C, hC, fun F hf B hB hq' ↦ h F hf B hB (hq F B hf hq')⟩

theorem withEpsilon.union {P Q : Family K n} (hp : withEpsilon K n P)
    (hq : withEpsilon K n Q) : withEpsilon K n (fun F B ↦ P F B ∨ Q F B) := by
  intro η hη
  obtain ⟨A, hA, h⟩ := hp η hη
  obtain ⟨D, _, h'⟩ := hq η hη
  refine ⟨max A D, lt_max_of_lt_left hA, ?_⟩
  intro F hf B hB hpq
  rcases hpq with hp | hq
  · exact (h F hf B hB hp).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · exact (h' F hf B hB hq).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem cubicCurveEstimate_of_published (pub : Claim.publishedCounting) (K : Type) [Field K]
    [NumberField K] (N : ℕ) (ε : ℝ) (hε : 0 < ε) : varietyEstimate K N 3 (· = 1) ε := by
  by_cases hN : 2 ≤ N
  · obtain ⟨A, _, hA, curves, _⟩ := pub K N hN
    obtain ⟨L, hL, logs⟩ := logPower_height_bound 12 hε
    refine ⟨A*3^2*L, by positivity, ?_⟩
    rintro I _ hi hd rfl B hB
    have h1 : 1 ≤ B := by linarith
    have hb := ((curves I 3 B hi hd hB).1 (by decide))
    refine hb.weaken ?_
    push_cast
    rw [Real.rpow_add (by linarith : 0 < B)]
    calc
      _ ≤ (A*3^2 * B^(1:ℝ)) * (L*B^ε) := by
        apply mul_le_mul _ (logs B hB) (pow_nonneg (Real.log_nonneg (by linarith)) _)
          (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) (by positivity)
      _ = _ := by ring
  · refine ⟨1, one_pos, ?_⟩
    rintro I _ _ hd rfl
    have hn := dimension_lt_ambient_of_degree hd (by decide)
    omega

theorem fiveAndSixfolds_of_cases : Inference.fiveAndSixfolds := by
  intro five six K _ _ N ε hε
  exact (five K N ε hε).union (six K N ε hε)

theorem lowDimensionalCubics_of_cases : Inference.lowDimensionalCubics := by
  intro pub two three four fiveSix seven K _ _ N ε hε
  have h := (cubicCurveEstimate_of_published pub K N ε hε).union <|
    ((two K N).raiseExponent hε.le).union <| (three K N ε hε).union <|
    (four K N ε hε).union <| (fiveSix K N ε hε).union (seven K N ε hε)
  exact h.monoFamily (fun d hd ↦ by omega)

theorem basesThroughFive_of_cases : Inference.basesThroughFive := by
  intro _ _ _ four five K _ _ n
  apply ((four K n).union (five K n)).monoFamily
  intro F _ _ hs
  have hn := effective_le_variables F
  omega

theorem otherSpans_of_cases : Inference.otherSpans := by
  intro common two K _ _ n
  apply ((common K n).1.union (two K n)).monoFamily
  intro F _ _ h
  obtain ⟨hn, hs, h⟩ := h
  by_cases hc : singularCodim F 3 <;> tauto

theorem largeOtherSpans_of_cases : Inference.largeOtherSpans := by
  intro common two K _ _ n
  obtain ⟨prior, classify⟩ := common K n
  apply (prior.union (two K n)).monoFamily
  intro F _ hf h
  obtain ⟨hn, hs, h⟩ := h
  have hs' : 8 ≤ effective F := by omega
  by_cases hc : singularCodim F 3
  · have := classify F hn hs' hf hc
    tauto
  · exact Or.inl ⟨hn, hs', Or.inl hc⟩

theorem atLeastTenEffective_of_cases : Inference.atLeastTenEffective := by
  intro quad prior K _ _ n
  refine ⟨quad K n, ((quad K n).union (prior K n)).monoFamily ?_⟩
  intro F _ _ hs
  have hn : 10 ≤ n := hs.trans (effective_le_variables F)
  have hs' : 9 ≤ effective F := by omega
  by_cases hc : singularCodim F 3
  · by_cases hq : quadricSpan F
    · exact Or.inl ⟨hs, hc, hq⟩
    · right; exact ⟨hn, hs', by tauto⟩
  · exact Or.inr ⟨hn, hs', Or.inl hc⟩

end DimensionGrowth
