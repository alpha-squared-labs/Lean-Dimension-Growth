/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricInertia
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.RingTheory.Valuation.Approximation
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.RingTheory.Valuation.ValuationSubring

/-! The lower field is dense in the fixed field of the decomposition
group for the chosen prolongation. The valuation need not be henselian. -/

public noncomputable section
open scoped WithZero Pointwise
namespace DimensionGrowth.Fourier

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

/-- In a finite Galois extension, elements fixed by the decomposition group
can be approximated to any prescribed precision by elements of the base field. -/
theorem decompositionFixed_approx (v : Valuation L ℤᵐ⁰) (hv : Function.Surjective v)
    (x : L) (hx : ∀ g : v.valuationSubring.decompositionSubgroup F, g.val x = x)
    (ε : ℤᵐ⁰) (hε : ε ≠ 0) : ∃ a : F, v (algebraMap F L a - x) < ε := by
  classical
  let H := v.valuationSubring.decompositionSubgroup F
  let B := IntermediateField.fixedField H
  let val : Gal(L/F) → Valuation L ℤᵐ⁰ := fun g ↦ v.comap g.toRingHom
  have surj (g : Gal(L/F)) : Function.Surjective (val g) := hv.comp g.surjective
  have eqVal (g : Gal(L/F)) : val g = v ↔ g ∈ H := by
    have hring : (val g).valuationSubring = g⁻¹ • v.valuationSubring := by
      ext y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      rfl
    constructor
    · intro eq
      have h : g⁻¹ ∈ H := hring.symm.trans (congrArg Valuation.valuationSubring eq)
      simpa using H.inv_mem h
    · intro h
      apply Valuation.eq_of_isEquiv_of_surjective (surj g) hv
      exact (Valuation.isEquiv_iff_valuationSubring ..).mpr (hring.trans (H.inv_mem h))
  obtain ⟨b, hb⟩ := Algebra.trace_surjective B L 1
  have sumOne : (∑ g : H, g.val b) = 1 := by
    calc
      _ = ∑ g : Gal(L/B), g b := Fintype.sum_equiv (IntermediateField.subgroupEquivAlgEquiv H).toEquiv _ _ (fun _ ↦ rfl)
      _ = 1 := by rw [← trace_eq_sum_automorphisms, hb, map_one]
  let I := Set.range val
  have honto (i : I) : Function.Surjective i.val := by
    obtain ⟨g, hg⟩ := i.property
    exact hg ▸ surj g
  let a (i : I) : L := if i.val = v then x*b else 0
  obtain ⟨y, hy⟩ := Valuation.exists_forall_sub_lt (fun i : I ↦ i.val)
    (fun i ↦ Valuation.isNontrivial_of_surjective (honto i))
    (fun i j h eq ↦ h (Subtype.ext (Valuation.eq_of_isEquiv_of_surjective (honto i) (honto j) eq)))
    a (fun _ ↦ ε) (fun _ ↦ hε)
  let target (g : Gal(L/F)) := if g ∈ H then x*g b else 0
  have close (g : Gal(L/F)) : v (g y - target g) < ε := by
    have h := hy ⟨val g, g, rfl⟩
    change v (g (y - (if val g = v then x*b else 0))) < ε at h
    rw [map_sub, eqVal g] at h
    by_cases hg : g ∈ H
    · simpa only [target, ite_eq_left hg, map_mul, hx ⟨g,hg⟩] using h
    · simpa only [target, ite_eq_right hg, map_zero] using h
  have sumTarget : (∑ g, target g) = x := by
    calc
      _ = ∑ g : H, x*g.val b := by
        simp only [target, ← Finset.sum_filter]
        exact Finset.sum_subtype _ (fun _ ↦ by simp) _
      _ = x := by rw [← Finset.mul_sum, sumOne, mul_one]
  refine ⟨Algebra.trace F L y, ?_⟩
  rw [trace_eq_sum_automorphisms, ← sumTarget, ← Finset.sum_sub_distrib]
  exact v.map_sum_lt hε (fun g _ ↦ close g)

/-- The restriction of the valuation to the decomposition field has exactly
the values already realized over the base field. -/
theorem decompositionFixed_sameValue (v : Valuation L ℤᵐ⁰) (hv : Function.Surjective v)
    (x : L) (hx : ∀ g : v.valuationSubring.decompositionSubgroup F, g.val x = x) :
    ∃ a : F, v (algebraMap F L a) = v x := by
  by_cases h : v x = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨a, ha⟩ := decompositionFixed_approx v hv x hx (v x) h
  exact ⟨a, v.map_eq_of_sub_lt ha⟩

section IntegralPowers
open IsLocalRing
variable {E M : Type*} [Field E] [Field M] [Algebra E M] (w : Valuation M ℤᵐ⁰)
local notation "U" => (w.valuationSubring.comap (algebraMap E M))
local notation "W" => w.valuationSubring
local notation "f" => placeInclusion (F := E) W

/-- A dense extension of discretely valued fields induces an isomorphism at
each finite precision on their valuation rings, expressed as exact contraction
of the maximal-ideal powers and surjectivity modulo each power. -/
theorem densePlace_powers [IsDiscreteValuationRing U]
    (dense : ∀ (x : M) (ε : ℤᵐ⁰), ε ≠ 0 → ∃ a : E, w (algebraMap E M a - x) < ε) :
    (∀ n : ℕ, (maximalIdeal W ^ n).comap f = maximalIdeal U ^ n) ∧
    (∀ (n : ℕ) (y : W), ∃ x : U, y - f x ∈ maximalIdeal W ^ n) := by
  let u := w.comap (algebraMap E M)
  have low : u.Integers U := Valuation.integer.integers u
  have high : w.Integers W := Valuation.integer.integers w
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible U
  have ht : w (f π : M) < 1 := low.valuation_irreducible_lt_one hπ
  have hp : 0 < w (f π : M) := low.valuation_irreducible_pos hπ
  have hm : maximalIdeal W = Ideal.span {f π} := by
    refine le_antisymm ?_ ((maximalIdeal W).span_singleton_le_iff_mem.mpr
      (mem_nonunits_iff.mpr ((Valuation.Integer.not_isUnit_iff_valuation_lt_one).2 ht)))
    intro y hy
    have hy' : w (y : M) < 1 := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp (mem_nonunits_iff.mp hy)
    apply Ideal.mem_span_singleton.mpr
    apply high.dvd_of_le
    by_cases hz : w (y : M) = 0
    · change w (y : M) ≤ _
      rw [hz]
      exact zero_le
    obtain ⟨a, ha⟩ := dense y _ hz
    have eq := w.map_eq_of_sub_lt ha
    let b : U := ⟨a, eq.le.trans hy'.le⟩
    have hb : b ∈ maximalIdeal U := mem_nonunits_iff.mpr (fun unit ↦
      hy'.ne (eq.symm.trans (low.one_of_isUnit unit)))
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hb
    exact eq.symm.le.trans (low.le_of_dvd hb)
  have upper (n : ℕ) (y : W) : y ∈ maximalIdeal W ^ n ↔ w (y : M) ≤ w (f π : M)^n := by
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton, high.dvd_iff_le]
    simp
  have lower (n : ℕ) (y : U) : y ∈ maximalIdeal U ^ n ↔ w (f y : M) ≤ w (f π : M)^n := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, low.dvd_iff_le]
    change _ ≤ u ((π : E)^n) ↔ _
    rw [map_pow]
    rfl
  constructor
  · intro n
    ext y
    exact (upper n (f y)).trans (lower n y).symm
  · intro n y
    obtain ⟨a, ha⟩ := dense y (w (f π : M)^n) (pow_ne_zero _ hp.ne')
    have hle := ha.le.trans (pow_le_one₀ zero_le ht.le)
    have integral : w (algebraMap E M a) ≤ 1 := by
      simpa only [sub_add_cancel] using (w.map_add (algebraMap E M a - y) y).trans (max_le hle y.property)
    refine ⟨⟨a,integral⟩, (upper n _).2 ?_⟩
    exact (w.map_sub_swap _ _).le.trans ha.le

end IntegralPowers

/-- At a given prolongation, the rings of integers of the base field and
of the decomposition field have the same quotients at every finite precision. -/
theorem decompositionFixed_powers (v : Valuation L ℤᵐ⁰) (hv : Function.Surjective v)
    [IsDiscreteValuationRing (v.valuationSubring.comap (algebraMap F L))] :
    let B := IntermediateField.fixedField (v.valuationSubring.decompositionSubgroup F)
    let W := (v.comap (algebraMap B L)).valuationSubring
    let U := W.comap (algebraMap F B)
    let f := placeInclusion (F := F) W
    (∀ n : ℕ, (IsLocalRing.maximalIdeal W ^ n).comap f = IsLocalRing.maximalIdeal U ^ n) ∧
    (∀ (n : ℕ) (y : W), ∃ x : U, y - f x ∈ IsLocalRing.maximalIdeal W ^ n) := by
  let B := IntermediateField.fixedField (v.valuationSubring.decompositionSubgroup F)
  let w := v.comap (algebraMap B L)
  have same : w.valuationSubring.comap (algebraMap F B) =
      v.valuationSubring.comap (algebraMap F L) := by
    ext z
    exact Iff.rfl
  have : IsDiscreteValuationRing (w.valuationSubring.comap (algebraMap F B)) := by
    rw [same]
    infer_instance
  apply densePlace_powers (E := F) w
  intro x ε hε
  exact decompositionFixed_approx v hv x (fun g ↦ x.property g) ε hε

end DimensionGrowth.Fourier
