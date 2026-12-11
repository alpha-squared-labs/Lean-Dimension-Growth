/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierInfinityOrders
public import Mathlib.FieldTheory.Finite.Valuation

/-! Ramification at a reduced Artin–Schreier pole, using the displacement
of a Bézout uniformizer and the integral expansion of every local integer.
The pole calculation is Stichtenoth, Algebraic Function Fields and Codes,
second edition, Proposition 3.7.8. -/

@[expose] public noncomputable section
open scoped WithZero Classical IntermediateField
open Finset Module TauCeti

namespace DimensionGrowth.ArtinSchreierInfinity

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Every nonidentity automorphism moves the same uniformizer by exactly
order m+1. The uniformizer is a Bézout monomial in y and a base uniformizer. -/
theorem uniformizer_displacement (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰)
    (nv : Function.Surjective v) (nw : Function.Surjective w)
    (above : (w.comap (algebraMap F E)).IsEquiv v) {y : E} {u : F}
    (root : y ^ p - y = algebraMap F E u) (gen : F⟮y⟯ = ⊤)
    {m : ℕ} (pos : 0 < m) (cop : p.Coprime m) (pole : v.ord u = -(m : ℤ)) :
    ∃ z : E, w.ord z = 1 ∧ ∀ σ : Gal(E/F), σ ≠ 1 →
      w (σ z - z) = WithZero.exp (-(m : ℤ) - 1) := by
  obtain ⟨_, he, hy⟩ := pole_orders v w nv nw above root gen pos cop pole
  have charE : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let _ : Algebra (ZMod p) E := (ZMod.castHom (m := p) dvd_rfl E).toAlgebra
  obtain ⟨t, ht⟩ := v.ord_surjective nv 1
  have ht' := above.ord_eq_ordIndex_mul nv t
  rw [Valuation.ord_comap] at ht'
  change w.ord (algebraMap F E t) = (restrictionIndex F w : ℤ) * v.ord t at ht'
  rw [he, ht, mul_one] at ht'
  let α := Int.gcdA (p : ℤ) (-(m : ℤ))
  let β := Int.gcdB (p : ℤ) (-(m : ℤ))
  have bezout : (p : ℤ) * α + -(m : ℤ) * β = 1 := by
    rw [show (p : ℤ) * α + -(m : ℤ) * β = _ from (Int.gcd_eq_gcd_ab _ _).symm]
    simpa using (show (p.gcd m : ℤ) = 1 by exact_mod_cast cop)
  have betaNZ : (β : E) ≠ 0 := by
    intro h
    have eq := congrArg (fun n : ℤ ↦ (n : E)) bezout
    simp [h, CharP.cast_eq_zero] at eq
  have betaVal : w (β : E) = 1 := by
    rw [← map_intCast (algebraMap (ZMod p) E)]
    apply Valuation.IsTrivialOn.eq_one
    intro h
    exact betaNZ (by rw [← map_intCast (algebraMap (ZMod p) E), h, map_zero])
  let z := y ^ β * (algebraMap F E t) ^ α
  have yn : y ≠ 0 := fun h ↦ by simp [h] at hy; omega
  have tn : t ≠ 0 := fun h ↦ by simp [h] at ht
  have htval := w.ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr tn : algebraMap F E t ≠ 0)
  have hzord : w.ord z = 1 := by
    rw [show z = _ from rfl, w.ord_mul (w.ne_zero_iff.mpr (zpow_ne_zero _ yn))
      (by rw [map_zpow₀]; exact zpow_ne_zero _ htval), w.ord_zpow, w.ord_zpow, ht', hy]
    linarith only [bezout]
  have zn : z ≠ 0 := fun h ↦ by simp [h] at hzord
  have yVal := w.valuation_eq_exp_neg_ord (w.ne_zero_iff.mpr yn)
  rw [hy, neg_neg] at yVal
  have zVal := w.valuation_eq_exp_neg_ord (w.ne_zero_iff.mpr zn)
  rw [hzord] at zVal
  refine ⟨z, hzord, fun σ hσ ↦ ?_⟩
  let c := (ArtinSchreier.translationHom root σ).toAdd
  have cn : c ≠ 0 := by
    intro h
    apply hσ
    apply ArtinSchreier.translationHom_injective root gen
    apply Multiplicative.toAdd.injective
    simpa [c] using h
  have cVal : w (ZMod.cast c : E) = 1 :=
    Valuation.IsTrivialOn.eq_one (v := w) c cn
  have hlt : w (ZMod.cast c : E) < w y := by
    rw [cVal, yVal, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact_mod_cast pos
  have hσz : σ z - z =
      ((y + ZMod.cast c) ^ β - y ^ β) * (algebraMap F E t) ^ α := by
    rw [show z = _ from rfl, map_mul, map_zpow₀, map_zpow₀, AlgEquiv.commutes,
      ArtinSchreier.aut_apply_eq_add_translationHom root σ, sub_mul]
  have val : w (σ z - z) = w z / w y := by
    rw [hσz, w.map_mul, w.map_add_zpow_sub_zpow hlt _ betaVal, cVal, mul_one,
      show z = _ from rfl, w.map_mul, map_zpow₀, map_zpow₀,
      zpow_sub₀ (w.ne_zero_iff.mpr yn), zpow_one, div_mul_eq_mul_div]
  rw [val, zVal, yVal, ← WithZero.exp_sub]
  congr 1
  ring

/-- Testing the lower ramification congruence on the entire valuation ring
reduces to one uniformizer in a totally ramified extension. -/
theorem integral_displacement [FiniteDimensional F E]
    (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) (nv : Function.Surjective v)
    (above : (w.comap (algebraMap F E)).IsEquiv v) (total : restrictionIndex F w = finrank F E)
    {z : E} (hz : w.ord z = 1) (σ : Gal(E/F)) (regularImage : w (σ z) ≤ 1) :
    ∀ x : E, w x ≤ 1 → w (σ x - x) ≤ w (σ z - z) := by
  intro x hx
  obtain ⟨c, hc, expand⟩ := integral_expansion v w nv above total hz hx
  have zn : z ≠ 0 := fun h ↦ by simp [h] at hz
  have regular : w z ≤ 1 := by
    rw [w.valuation_eq_exp_neg_ord (w.ne_zero_iff.mpr zn), hz, ← WithZero.exp_zero, WithZero.exp_le_exp]
    decide
  rw [expand, map_sum, ← sum_sub_distrib]
  apply w.map_sum_le
  intro i _
  rw [map_mul, map_pow, AlgEquiv.commutes, ← mul_sub, w.map_mul]
  have bound := w.map_pow_sub_pow_le regularImage regular i.val
  rw [one_pow, mul_one] at bound
  have coeff : w (algebraMap F E (c i)) ≤ 1 :=
    (Valuation.isEquiv_iff_val_le_one.mp above).mpr (hc i)
  exact (mul_le_mul_of_nonneg_right coeff zero_le).trans ((one_mul _).le.trans bound)

end DimensionGrowth.ArtinSchreierInfinity
