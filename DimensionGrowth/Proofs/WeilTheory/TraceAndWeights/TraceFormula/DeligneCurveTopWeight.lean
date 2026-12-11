/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.MatrixCoinvariantFrobenius
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The degree-two term of Weil II (1.8.1.1) for a smooth geometrically
connected curve. A single closed point of any positive residue degree
bounds the eigenvalues of geometric coinvariants. The Tate twist increases
the weights by two under a Frobenius-equivariant top cohomology comparison. -/

@[expose] public noncomputable section

open Stacks.EtaleCohomology Matrix
namespace DimensionGrowth.Deligne

variable {E Γ : Type*} [Field E] [Group Γ] {r : ℕ}
  (ι : E →+* ℂ) (H : Subgroup Γ) [H.Normal] (τ : Γ →* GL (Fin r) E)
  (φ : Γ) {g : Γ} {d : ℕ} (hd : 0 < d) (hg : (φ ^ d)⁻¹ * g ∈ H)
include hd hg

/-- A Frobenius element of residue degree d lifts the d-th power of every
eigenvalue on the geometric coinvariants. Descent of the norm through that
power preserves its weight, including its integrality. -/
theorem geometricCoinvariant_weight_at_point {q : ℝ} (hq : 0 < q) (w : ℤ)
    (point : ∀ z : ℂ, (((τ g : Matrix (Fin r) (Fin r) E)).charpoly.map ι).IsRoot z →
      ∃ a : ℤ, a ≤ w ∧ ‖z‖ = (q ^ d) ^ ((a : ℝ) / 2))
    {z : ℂ} (hz : ((coinvariantsFrobenius H τ φ).charpoly.map ι).IsRoot z) :
    ∃ a : ℤ, a ≤ w ∧ ‖z‖ = q ^ ((a : ℝ) / 2) := by
  obtain ⟨a, ha, hn⟩ := point (z ^ d)
    (isRoot_charpoly_pow_of_isRoot_coinvariantsFrobenius H ι τ φ hg hz)
  refine ⟨a, ha, (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hq.le _) hd.ne').mp ?_⟩
  simpa only [norm_pow, Real.rpow_pow_comm hq.le] using hn

/-- Under the geometric coinvariant comparison for top compact cohomology,
a pointwise mixed stalk bounds the weights of the actual degree-two
Frobenius. The factor q is the Frobenius on the Tate twist (-1). -/
theorem curveTopFrobenius_weights [CharZero E] {T : Type*} [AddCommGroup T] [Module E T]
    [FiniteDimensional E T] (F₂ : Module.End E T) {q : ℕ} (hq : 0 < q) (w : ℤ)
    (point : ∀ z : ℂ, ((τ g : Matrix (Fin r) (Fin r) E).charpoly.map ι).IsRoot z →
      ∃ a : ℤ, a ≤ w ∧ ‖z‖ = ((q : ℝ) ^ d) ^ ((a : ℝ) / 2))
    (e : T ≃ₗ[E] Representation.Coinvariants ((matrixRepresentation τ).comp H.subtype))
    (equivariance : ∀ v, e (F₂ v) = (q : E) • coinvariantsFrobenius H τ φ (e v))
    {z : ℂ} (hz : (F₂.charpoly.map ι).IsRoot z) :
    ∃ a : ℤ, a ≤ w + 2 ∧ ‖z‖ = (q : ℝ) ^ ((a : ℝ) / 2) := by
  have eq : F₂ = e.symm.conj ((q : E) • coinvariantsFrobenius H τ φ) := by
    ext v
    apply e.injective
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply, equivariance]
  rw [eq, LinearEquiv.charpoly_conj] at hz
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have root := isRoot_charpoly_div_of_isRoot_charpoly_smul ι _ (Nat.cast_ne_zero.mpr hq.ne') hz
  obtain ⟨a, ha, hn⟩ := geometricCoinvariant_weight_at_point ι H τ φ hd hg pos w point root
  rw [map_natCast, norm_div, Complex.norm_natCast, div_eq_iff pos.ne'] at hn
  refine ⟨a + 2, by omega, ?_⟩
  rw [hn, Int.cast_add, Int.cast_ofNat, add_div, div_self two_ne_zero, Real.rpow_add pos,
    Real.rpow_one]


/-- The numerical hypothesis on the top term in (1.8.1.1), expressed for
the roots with multiplicities of the cohomological Frobenius. -/
theorem curveTopFrobenius_norm_le [CharZero E] {T : Type*} [AddCommGroup T] [Module E T]
    [FiniteDimensional E T] (F₂ : Module.End E T) {q : ℕ} (hq : 0 < q) (w : ℤ)
    (point : ∀ z : ℂ, ((τ g : Matrix (Fin r) (Fin r) E).charpoly.map ι).IsRoot z →
      ∃ a : ℤ, a ≤ w ∧ ‖z‖ = ((q : ℝ) ^ d) ^ ((a : ℝ) / 2))
    (e : T ≃ₗ[E] Representation.Coinvariants ((matrixRepresentation τ).comp H.subtype))
    (equivariance : ∀ v, e (F₂ v) = (q : E) • coinvariantsFrobenius H τ φ (e v)) :
    ∀ z ∈ (F₂.charpoly.map ι).roots, ‖z‖ ≤ (q : ℝ) ^ (((w : ℝ) + 2) / 2) := by
  intro z hz
  obtain ⟨a, ha, eq⟩ := curveTopFrobenius_weights ι H τ φ hd hg F₂ hq w point e equivariance
    (Polynomial.isRoot_of_mem_roots hz)
  rw [eq]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq : (1 : ℝ) ≤ q)
  have h : (a : ℝ) ≤ (w : ℝ) + 2 := by exact_mod_cast ha
  linarith

end DimensionGrowth.Deligne
