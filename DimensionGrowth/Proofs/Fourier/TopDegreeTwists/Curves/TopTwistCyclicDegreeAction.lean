/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCoefficients
import Mathlib.Data.ZMod.Aut
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement

/-! An odd-order deck group acts trivially on a cyclic two-power top
cohomology group. No compatible choice of generators at the levels is
needed. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

theorem twoPowerCyclic_character_fixed {k R M : Type} [Field k] [Fintype k] [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (e : M ≃+ ZMod (2^n))
    (ψ : AddChar k R) (odd : ringChar k≠2) (a : k) (x : M) : ψ a • x=x := by
  cases n with
  | zero =>
    have : Subsingleton (ZMod (2^0)) := inferInstanceAs (Subsingleton (ZMod 1))
    exact e.injective (Subsingleton.elim ..)
  | succ n =>
    let m := 2^(n+1)
    let φ := (DistribMulAction.toAddAut Rˣ M).comp ψ.toMonoidHom.toHomUnits
    let g := φ (Multiplicative.ofAdd a)
    let aut : AddAut M ≃ AddAut (ZMod m) := {
      toFun := fun u ↦ (e.symm.trans u).trans e
      invFun := fun v ↦ (e.trans v).trans e.symm
      left_inv := fun u ↦ by ext y; simp
      right_inv := fun v ↦ by ext y; simp }
    have card : Nat.card (Multiplicative (AddAut M))=2^n := by
      change Nat.card (AddAut M)=_
      rw [Nat.card_congr aut,Nat.card_congr (ZMod.AddAutEquivUnits m).toEquiv]
      change Nat.card (ZMod m)ˣ=_
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ Nat.prime_two]
      simp
    have two : orderOf g ∣ 2^n := card ▸ orderOf_dvd_natCard g
    have o : orderOf g ∣ Fintype.card k :=
      (orderOf_map_dvd φ (Multiplicative.ofAdd a)).trans (by
        rw [←Nat.card_eq_fintype_card]
        change orderOf (Multiplicative.ofAdd a) ∣ Nat.card (Multiplicative k)
        exact orderOf_dvd_natCard _)
    have cop : Nat.Coprime (Fintype.card k) (2^n) :=
      (Nat.coprime_two_right.mpr ((Nat.odd_iff).mpr (FiniteField.odd_card_of_char_ne_two odd))).pow_right n
    have trivial : g=1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop o two)
    exact congrArg (fun v : Multiplicative (AddAut M) ↦ v.toAdd x) trivial

end DimensionGrowth
