/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierInfinityBreak
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierInfinityExtension
public import Mathlib.RingTheory.Valuation.RamificationGroup

/-! The lower ramification groups of the splitting field of a reduced
Artin–Schreier equation, taken on the actual valuation ring at its pole. -/

@[expose] public noncomputable section
open scoped WithZero Classical IntermediateField Pointwise
open Module TauCeti

namespace DimensionGrowth.ArtinSchreierInfinity

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The lower group of the valuation at level i in the ambient Galois
group. It is the inertia subgroup of the ideal 𝔪^(i+1) for the action of
the decomposition group on the valuation ring. -/
def lowerGroup (F : Type*) [Field F] [Algebra F E] (w : Valuation E ℤᵐ⁰) (i : ℕ) :
    Subgroup (Gal(E/F)) :=
  ((IsLocalRing.maximalIdeal w.valuationSubring ^ (i + 1)).inertia
    (w.valuationSubring.decompositionSubgroup F)).map (w.valuationSubring.decompositionSubgroup F).subtype

private theorem mem_maximalIdeal_pow (w : Valuation E ℤᵐ⁰) (nw : Function.Surjective w)
    (n : ℕ) (a : w.valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal w.valuationSubring ^ n ↔ w a ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨t, ht⟩ := nw (WithZero.exp (-1 : ℤ))
  let π : w.valuationSubring := ⟨t, by
    rw [Valuation.mem_valuationSubring_iff, ht, ← WithZero.exp_zero, WithZero.exp_le_exp]
    decide⟩
  have hπ : w (π : E) = WithZero.exp (-1 : ℤ) := ht
  have gen : IsLocalRing.maximalIdeal w.valuationSubring = Ideal.span {π} := by
    ext b
    rw [w.mem_maximalIdeal_iff, Ideal.mem_span_singleton, (Valuation.integer.integers w).dvd_iff_le]
    change w (b : E) < 1 ↔ w (b : E) ≤ w (π : E)
    rw [hπ]
    rcases eq_or_ne (w (b : E)) 0 with h | h
    · simp [h]
    rw [w.valuation_eq_exp_neg_ord h, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega
  rw [gen, Ideal.span_singleton_pow, Ideal.mem_span_singleton, (Valuation.integer.integers w).dvd_iff_le]
  change w (a : E) ≤ w ((π : E) ^ n) ↔ _
  rw [map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul]
  simp

private theorem mem_lower_iff (w : Valuation E ℤᵐ⁰) (nw : Function.Surjective w) (i : ℕ)
    (σ : Gal(E/F)) : σ ∈ lowerGroup F w i ↔ σ ∈ w.valuationSubring.decompositionSubgroup F ∧
      ∀ x : E, w x ≤ 1 → w (σ x - x) ≤ WithZero.exp (-(i : ℤ) - 1) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g.property, fun x hx ↦ ?_⟩
    have bound := (mem_maximalIdeal_pow w nw (i + 1) _).mp (Ideal.mem_inertia.mp hg ⟨x, hx⟩)
    change w ((g : Gal(E/F)) x - x) ≤ _ at bound
    change w ((g : Gal(E/F)) x - x) ≤ _
    simpa only [Nat.cast_add, Nat.cast_one, neg_add, sub_eq_add_neg] using bound
  · rintro ⟨hg, bound⟩
    let g : w.valuationSubring.decompositionSubgroup F := ⟨σ, hg⟩
    refine ⟨g, Ideal.mem_inertia.mpr (fun x ↦ (mem_maximalIdeal_pow w nw _ _).mpr ?_), rfl⟩
    change w (σ (x : E) - (x : E)) ≤ _
    simpa only [Nat.cast_add, Nat.cast_one, neg_add, sub_eq_add_neg] using bound x x.property

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The complete lower filtration of the degree-p Artin–Schreier cover at
a pole of order m prime to p. All levels from 0 through m are the full
Galois group, and every larger level is trivial. -/
theorem lowerGroups (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰)
    (nv : Function.Surjective v) (nw : Function.Surjective w)
    (above : (w.comap (algebraMap F E)).IsEquiv v) {y : E} {u : F}
    (root : y ^ p - y = algebraMap F E u) (gen : F⟮y⟯ = ⊤)
    {m : ℕ} (pos : 0 < m) (cop : p.Coprime m) (pole : v.ord u = -(m : ℤ)) (i : ℕ) :
    lowerGroup F w i = if i ≤ m then ⊤ else ⊥ := by
  obtain ⟨deg, e, _⟩ := pole_orders v w nv nw above root gen pos cop pole
  let _ : FiniteDimensional F E := Module.finite_of_finrank_pos (deg.symm ▸ (Fact.out : p.Prime).pos)
  obtain ⟨z, hz, displ⟩ := uniformizer_displacement v w nv nw above root gen pos cop pole
  have zn : z ≠ 0 := fun h ↦ by simp [h] at hz
  have reg : w z ≤ 1 := by
    rw [w.valuation_eq_exp_neg_ord (w.ne_zero_iff.mpr zn), hz, ← WithZero.exp_zero, WithZero.exp_le_exp]
    decide
  have cap : WithZero.exp (-(m : ℤ) - 1) ≤ 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have all (σ : Gal(E/F)) (x : E) (hx : w x ≤ 1) : w (σ x - x) ≤ WithZero.exp (-(m : ℤ) - 1) := by
    rcases eq_or_ne σ 1 with rfl | non
    · simp
    have shift := displ σ non
    have rz : w (σ z) ≤ 1 := by
      calc
        w (σ z) = w ((σ z - z) + z) := by rw [sub_add_cancel]
        _ ≤ max (w (σ z - z)) (w z) := w.map_add _ _
        _ ≤ 1 := max_le (shift.le.trans cap) reg
    exact (integral_displacement v w nv above (e.trans deg.symm) hz σ rz x hx).trans shift.le
  have preserves (σ : Gal(E/F)) (x : E) (hx : w x ≤ 1) : w (σ x) ≤ 1 := by
    calc
      w (σ x) = w ((σ x - x) + x) := by rw [sub_add_cancel]
      _ ≤ max (w (σ x - x)) (w x) := w.map_add _ _
      _ ≤ 1 := max_le ((all σ x hx).trans cap) hx
  have decomposes (σ : Gal(E/F)) : σ ∈ w.valuationSubring.decompositionSubgroup F := by
    rw [← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff]
    ext x
    rw [ValuationSubring.mem_inv_pointwise_smul_iff, AlgEquiv.smul_def]
    exact ⟨fun hx ↦ by simpa using preserves σ⁻¹ (σ x) hx, preserves σ x⟩
  by_cases level : i ≤ m
  · rw [ite_eq_left level, eq_top_iff]
    intro σ _
    refine (mem_lower_iff w nw i σ).mpr ⟨decomposes σ, fun x hx ↦ (all σ x hx).trans ?_⟩
    rw [WithZero.exp_le_exp]
    omega
  · rw [ite_eq_right level, eq_bot_iff]
    intro σ hσ
    change σ = 1
    by_contra non
    have b := ((mem_lower_iff w nw i σ).mp hσ).2 z reg
    rw [displ σ non, WithZero.exp_le_exp] at b
    omega

end DimensionGrowth.ArtinSchreierInfinity
