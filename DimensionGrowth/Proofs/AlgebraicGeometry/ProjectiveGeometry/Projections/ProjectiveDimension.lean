/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Algebra.Order.Polynomial

/-! The degree bound for a variety filling its ambient dimension.
This makes the maximum over dimensions in the uniform estimate finite. -/

public noncomputable section
open Filter Polynomial
namespace DimensionGrowth

theorem hilbertFunction_le_ambient {k : Type*} [Field k] {N : ℕ}
    (I : Ideal (Poly k (N+1))) (t : ℕ) : hilbertFunction I t ≤ (t+N).choose N := by
  refine (Submodule.finrank_map_le (Ideal.Quotient.mkₐ k I).toLinearMap
    (MvPolynomial.homogeneousSubmodule (Fin (N+1)) k t)).trans_eq ?_
  simp only [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq, show N+1+t-1 = t+N by omega, Nat.choose_symm_add]

theorem eventually_pos_eval_nat (P : ℚ[X]) (h : 0 < P.leadingCoeff) :
    ∀ᶠ t : ℕ in atTop, 0 < P.eval (t : ℚ) := by
  by_cases hd : 0 < P.degree
  · exact ((P.tendsto_atTop_of_leadingCoeff_nonneg hd h.le).comp tendsto_natCast_atTop_atTop
      ).eventually_gt_atTop 0
  have hc := P.eq_C_of_degree_le_zero (le_of_not_gt hd)
  rw [hc] at h ⊢
  exact Filter.Eventually.of_forall fun _ ↦ by simpa only [eval_C, leadingCoeff_C] using h

/-- A subscheme of projective N-space of degree at least two has dimension
strictly less than N. Only the eventual Hilbert polynomial is required. -/
theorem dimension_lt_ambient_of_degree {k : Type*} [Field k] {N d δ : ℕ}
    {I : Ideal (Poly k (N+1))} (h : DimDegree I d δ) (hδ : 1 < δ) : d < N := by
  obtain ⟨P, hp, hd, hl, T, hT⟩ := h
  let A := C (N.factorial : ℚ) * P
  let Q := (X + C (N : ℚ))^N
  have hf (j : ℕ) : (0 : ℚ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hP : 0 < P.leadingCoeff := pos_of_mul_pos_left (by rw [hl]; exact_mod_cast
    (Nat.zero_lt_one.trans hδ)) (hf d).le
  have ha : A.natDegree = d := by
    simp only [A, natDegree_mul (C_ne_zero.mpr (hf N).ne') hp, natDegree_C, zero_add, hd]
  have hq : Q.natDegree = N := by simp only [Q, natDegree_pow, natDegree_X_add_C, mul_one]
  have hlA : A.leadingCoeff = N.factorial * P.leadingCoeff := by
    simp only [A, leadingCoeff_mul, leadingCoeff_C]
  have hlQ : Q.leadingCoeff = 1 := ((monic_X_add_C (N:ℚ)).pow N).leadingCoeff
  have hbound (t : ℕ) (ht : T ≤ t) : A.eval (t : ℚ) ≤ Q.eval (t : ℚ) := by
    have hb := (Nat.cast_le (α := ℚ)).mpr (hilbertFunction_le_ambient I t)
    have hb' := (le_div_iff₀ (hf N)).mp (hb.trans (Nat.choose_le_pow_div N (t+N)))
    simpa only [A, Q, eval_mul, eval_C, eval_pow, eval_add, eval_X, hT t ht, Nat.cast_add,
      mul_comm (N.factorial : ℚ)] using hb'
  by_contra! hn
  have hpositive : 0 < (A-Q).leadingCoeff := by
    rcases hn.eq_or_lt with rfl | hlt
    · have he : A.degree = Q.degree := by
        rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr (hf N).ne') hp),
          degree_eq_natDegree ((monic_X_add_C (N:ℚ)).pow N).ne_zero, ha, hq]
      have hn' : Q.leadingCoeff < A.leadingCoeff := by
        rw [hlA, mul_comm, hl, hlQ]; exact_mod_cast hδ
      rw [leadingCoeff_sub_of_degree_eq he hn'.ne']
      exact sub_pos.mpr hn'
    · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree (by rwa [hq, ha])), hlA]
      exact mul_pos (hf N) hP
  obtain ⟨t, ht, hpos⟩ := ((eventually_ge_atTop T).and (eventually_pos_eval_nat _ hpositive)).exists
  rw [eval_sub, sub_pos] at hpos
  exact hpos.not_ge (hbound t ht)

end DimensionGrowth
