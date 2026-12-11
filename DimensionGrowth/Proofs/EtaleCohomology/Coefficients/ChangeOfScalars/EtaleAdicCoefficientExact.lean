/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicSpecialization
public import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Exactness at the actual reductions of the original ℤℓ-coefficient tower. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleSpecialization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "A" => ℤ_[ℓ]
local notation "m" => Ideal.span ({(ℓ : A)} : Set A)
local notation "N" n:arg => (coefficientTower ℓ).obj (op n)
local notation "red" n:arg => (coefficientTower ℓ).map (homOfLE (Nat.le_succ n)).op

/-- Each transition of the coefficient tower is a short exact extension by its
first level, as modules over the fixed ring of ℓ-adic integers. -/
theorem coefficientTower_shortExact (n : ℕ) :
    ∃ (f : N 0 ⟶ N (n+1)) (w : f ≫ red n = 0), (ShortComplex.mk f (red n) w).ShortExact := by
  let B := Ideal.map (Ideal.Quotient.mk (m^(n+1+1))) (m^(n+1))
  have ker (x : N (n+1)) : (red n) x = 0 ↔ x ∈ B := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I := m^(n+1+1)) x
    simp only [coefficientTower, Functor.ofOpSequence_map_homOfLE_succ]
    change Ideal.Quotient.mk (m^(n+1)) y = 0 ↔ Ideal.Quotient.mk (m^(n+1+1)) y ∈ B
    exact Ideal.Quotient.eq_zero_iff_mem.trans
      (Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (Nat.le_succ (n+1)))).symm
  have nonzero : m ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  let e₀ : (N 0) ≃ₗ[A] (A ⧸ m) := Submodule.quotEquivOfEq _ _ (pow_one m)
  let e : (N 0) ≃ₗ[A] B := (e₀.trans (Ideal.quotEquivPowQuotPowSucc (I := m) ⟨_,rfl⟩ nonzero (n+1))).trans
    (Ideal.powQuotPowSuccLinearEquivMapMkPowSuccPow m (n+1))
  let f : N 0 ⟶ N (n+1) := ModuleCat.ofHom ((B.restrictScalars A).subtype.comp e.toLinearMap)
  have w : f ≫ red n = 0 := by ext x; exact (ker _).mpr (e x).property
  let S := ShortComplex.mk f (red n) w
  have onto : Function.Surjective (red n) := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := m^(n+1)) x
    refine ⟨Ideal.Quotient.mk (m^(n+1+1)) a, ?_⟩
    simp only [coefficientTower, Functor.ofOpSequence_map_homOfLE_succ]
    rfl
  refine ⟨f, w, {
    mono_f := (ModuleCat.mono_iff_injective _).mpr (Subtype.val_injective.comp e.injective)
    epi_g := (ModuleCat.epi_iff_surjective _).mpr onto
    exact := S.moduleCat_exact_iff_ker_sub_range.mpr ?_ }⟩
  intro x hx
  refine ⟨e.symm ⟨x,(ker x).mp hx⟩, ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x,(ker x).mp hx⟩)

end DimensionGrowth.EtaleSpecialization
