/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-! Passing uniform bounds from dense opens in integral parameter
subspaces to all field-valued points of a Noetherian parameter ring. -/
public section
namespace DimensionGrowth.BettiPhaseGraph

/-- It suffices to bound the fibres on one nonempty principal open in
each integral closed parameter subspace. The global bound precedes the
choice of field, including its characteristic. -/
theorem uniformBound_of_generic {A : Type} [CommRing A] [IsNoetherianRing A]
    (P : ∀ (k : Type) [Field k], (A →+* k) → ℕ → Prop)
    (mono : ∀ (k : Type) [Field k] (φ : A →+* k) {a b}, a ≤ b → P k φ a → P k φ b)
    (generic : ∀ I : Ideal A, I.IsPrime → ∃ h ∉ I, ∃ b : ℕ,
      ∀ (k : Type) [Field k] (φ : A →+* k), I ≤ RingHom.ker φ → φ h ≠ 0 → P k φ b) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] (φ : A →+* k), P k φ b := by
  classical
  let bounded (I : Ideal A) := ∃ b : ℕ, ∀ (k : Type) [Field k] (φ : A →+* k),
    I ≤ RingHom.ker φ → P k φ b
  have all (I : Ideal A) : bounded I := by
    induction I using IsNoetherian.induction with
    | hgt I ih =>
      have after (a : A) (ha : a ∉ I) : ∃ b : ℕ, ∀ (k : Type) [Field k] (φ : A →+* k),
          I ≤ RingHom.ker φ → φ a = 0 → P k φ b := by
        have lt : I < I ⊔ Ideal.span {a} := lt_of_le_of_ne le_sup_left (fun eq ↦
          let le : Ideal.span {a} ≤ I := eq ▸ le_sup_right
          ha (le (Ideal.subset_span (Set.mem_singleton a))))
        obtain ⟨b, hb⟩ := ih _ lt
        exact ⟨b, fun k _ φ hI h ↦ hb k φ (sup_le hI (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)))⟩
      by_cases prime : Ideal.IsPrime I
      · obtain ⟨h, outside, d, good⟩ := generic I prime
        obtain ⟨b, bad⟩ := after h outside
        refine ⟨max d b, fun k _ φ hI ↦ ?_⟩
        by_cases zero : φ h = 0
        · exact mono k φ (le_max_right ..) (bad k φ hI zero)
        · exact mono k φ (le_max_left ..) (good k φ hI zero)
      · rcases Ideal.not_isPrime_iff.mp prime with rfl | ⟨x, hx, y, hy, hxy⟩
        · exact ⟨0, fun k _ φ hI ↦ (RingHom.ker_ne_top φ (top_unique hI)).elim⟩
        · obtain ⟨a, left⟩ := after x hx
          obtain ⟨b, right⟩ := after y hy
          refine ⟨max a b, fun k _ φ hI ↦ ?_⟩
          have zero : φ x * φ y = 0 := (map_mul φ x y).symm.trans (hI hxy)
          rcases mul_eq_zero.mp zero with zx | zy
          · exact mono k φ (le_max_left ..) (left k φ hI zx)
          · exact mono k φ (le_max_right ..) (right k φ hI zy)
  obtain ⟨b, h⟩ := all ⊥
  exact ⟨b, fun k _ φ ↦ h k φ bot_le⟩

end DimensionGrowth.BettiPhaseGraph
