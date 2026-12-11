/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierLowerGroups
public import TauCeti.RingTheory.LocalRing.Herbrand.Basic

/-! The single lower break at an Artin–Schreier pole in upper numbering.
The index is a real number and the group is the Herbrand upper group of
the action on the actual valuation subring. -/

@[expose] public noncomputable section
open scoped Classical WithZero
open TauCeti.IsLocalRing

namespace DimensionGrowth.ArtinSchreierInfinity

private theorem upper_of_single_lower {G S : Type*} [Group G] [Finite G]
    [CommRing S] [IsLocalRing S] [MulSemiringAction G S] {m : ℕ}
    (groups : ∀ i : ℕ, ramificationGroup G S i = if i ≤ m then ⊤ else ⊥) (u : ℝ) :
    upperRamificationGroup G S u = if u ≤ m then ⊤ else ⊥ := by
  have lower (t : ℝ) : ramificationGroupReal G S t = if t ≤ m then ⊤ else ⊥ := by
    by_cases ht : t ≤ m
    · rw [ite_eq_left ht, eq_top_iff]
      have full : ramificationGroupReal G S ((m : ℤ) : ℝ) = ⊤ := by
        rw [ramificationGroupReal_intCast, groups, ite_eq_left le_rfl]
      rw [← full]
      exact ramificationGroupReal_antitone G S (by simpa using ht)
    · rw [ite_eq_right ht, eq_bot_iff, ramificationGroupReal_def]
      have step : (m : ℤ) < ⌈t⌉ := Int.lt_ceil.mpr (by simpa using lt_of_not_ge ht)
      have high : (((m + 1 : ℕ) : ℤ)) ≤ ⌈t⌉ := by omega
      have last := groups (m + 1)
      rw [ite_eq_right (by omega)] at last
      exact (ramificationGroup_antitone G S high).trans_eq last
  have atZero : ramificationGroup G S 0 = ⊤ := by simpa using groups 0
  have atBreak : herbrandFun G S m = m :=
    herbrandFun_eq_self_of_forall_eq G S (by linarith [Nat.cast_nonneg (α := ℝ) m]) (fun t _ ht ↦ by
      rw [lower, ite_eq_left ht, atZero])
  have order : inverseHerbrandFun G S u ≤ m ↔ u ≤ m := by
    rw [inverseHerbrandFun_le_iff, atBreak]
  rw [upperRamificationGroup_def, lower, if_congr order rfl rfl]

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The upper group at a real index, inside the Galois group of the
chosen extension. -/
def upperGroup (F : Type*) [Field F] [Algebra F E] (w : Valuation E ℤᵐ⁰) (u : ℝ) :
    Subgroup (Gal(E/F)) :=
  (upperRamificationGroup (w.valuationSubring.decompositionSubgroup F) w.valuationSubring u).map
    (w.valuationSubring.decompositionSubgroup F).subtype

/-- A single lower break gives the same single upper break. This computes
the completed interval up to and including m and every real index above it. -/
theorem upperGroups_of_lowerGroups [FiniteDimensional F E] (w : Valuation E ℤᵐ⁰) {m : ℕ}
    (groups : ∀ i, lowerGroup F w i = if i ≤ m then ⊤ else ⊥) (u : ℝ) :
    upperGroup F w u = if u ≤ m then ⊤ else ⊥ := by
  let O := w.valuationSubring
  let D := O.decompositionSubgroup F
  have mapped (i : ℕ) : (ramificationGroup D O i).map D.subtype = lowerGroup F w i := by
    rw [ramificationGroup_def, show ((i : ℤ) + 1).toNat = i + 1 by omega]
    rfl
  have full : D = ⊤ := by
    apply top_unique
    have le := Subgroup.map_subtype_le (H := D) (ramificationGroup D O (0 : ℕ))
    simpa only [mapped, groups, Nat.zero_le, ite_true] using le
  have topImage : (⊤ : Subgroup D).map D.subtype = ⊤ :=
    D.subtype.range_eq_map.symm.trans (D.range_subtype.trans full)
  have natural (i : ℕ) :
      ramificationGroup D O i = if i ≤ m then ⊤ else ⊥ := by
    apply Subgroup.map_injective D.subtype_injective
    rw [mapped, groups]
    split_ifs
    · exact topImage.symm
    · exact (Subgroup.map_bot _).symm
  change (upperRamificationGroup D O u).map D.subtype = _
  rw [upper_of_single_lower natural]
  split_ifs
  · exact topImage
  · exact Subgroup.map_bot _

end DimensionGrowth.ArtinSchreierInfinity
