/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Large-characteristic deck scalars on a finite product of two-power degree groups. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth
private theorem twoTorsion_coordinate {d : ℕ} [NeZero d] {u v : ZMod d}
    (hu : u + u = 0) (hv : v + v = 0) (same : u = 0 ↔ v = 0) : u = v := by
  by_cases h : u = 0
  · exact h.trans (same.mp h).symm
  have uval := ((ZMod.neg_eq_self_iff u).mp (neg_eq_iff_add_eq_zero.mpr hu)).resolve_left h
  have vval := ((ZMod.neg_eq_self_iff v).mp (neg_eq_iff_add_eq_zero.mpr hv)).resolve_left (same.not.mp h)
  apply ZMod.val_injective
  omega

private theorem twoTorsion_scalar_fixed {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {m n p : ℕ} (e : M ≃+ (Fin m → ZMod (2^n))) (c : R) (period : c^p = 1)
    (hp : p.Prime) (large : 2^m < p) (x : M) (torsion : x+x=0) : c • x = x := by
  let T := {x : M // x+x=0}
  let index (y : T) (i : Fin m) := decide (e y.val i = 0)
  have van (y : T) (i : Fin m) : e y.val i + e y.val i = 0 := by
    have eq := congrArg (fun w : Fin m → ZMod (2^n) ↦ w i) (show e y.val + e y.val = 0 by
      rw [← map_add,y.property,map_zero])
    exact eq
  have inj : Function.Injective index := by
    intro y z eq
    apply Subtype.ext (e.injective (funext fun i ↦ twoTorsion_coordinate (van y i) (van z i) ?_))
    simpa only [index,decide_eq_decide] using congrFun eq i
  let := Fintype.ofInjective index inj
  have small : Fintype.card T < p :=
    (Fintype.card_le_of_injective index inj).trans_lt (by simpa using large)
  let f (y : T) : T := ⟨c • y.val, by rw [← smul_add,y.property,smul_zero]⟩
  have iter (j : ℕ) (y : T) : (f^[j] y).val = c^j • y.val := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_smul]
      exact congrArg (c • ·) ih
  let y : T := ⟨x,torsion⟩
  have periodic : Function.IsPeriodicPt f p y :=
    Subtype.ext ((iter p y).trans (by rw [period,one_smul]))
  have short := (Function.minimalPeriod_le_card (f := f) (x := y)).trans_lt small
  have one := ((Nat.dvd_prime hp).mp periodic.minimalPeriod_dvd).resolve_right short.ne
  exact congrArg Subtype.val (Function.minimalPeriod_eq_one_iff_isFixedPt.mp one)

/-- A geometric degree group with at most m independent two-power summands
has trivial additive deck-scalar action once the characteristic exceeds 2ᵐ.
The cutoff is independent of the coefficient level. -/
theorem twoPowerProduct_character_fixed {k R M : Type} [Field k] [Fintype k] [CommRing R]
    [AddCommGroup M] [Module R M] {m n : ℕ} (e : M ≃+ (Fin m → ZMod (2^n)))
    (ψ : AddChar k R) (odd : ringChar k ≠ 2) (large : 2^m < ringChar k) (a : k) (x : M) :
    ψ a • x = x := by
  let p := ringChar k
  let c := ψ a
  have hp : p.Prime := CharP.char_is_prime k p
  have period : c^p = 1 := by
    rw [show c = ψ a from rfl,← ψ.map_nsmul_eq_pow,nsmul_eq_mul,CharP.cast_eq_zero k p,zero_mul,
      ψ.map_zero_eq_one]
  have fix (j : ℕ) (y : M) (zero : (2^j : ℕ) • y = 0) : c • y = y := by
    induction j generalizing y with
    | zero =>
      have eq : y = 0 := by simpa using zero
      rw [eq,smul_zero]
    | succ j ih =>
      let d := c • y - y
      have two : d+d=0 := by
        have on := ih (2 • y) (by rwa [← mul_smul,← pow_succ])
        rw [two_nsmul, smul_add] at on
        calc
          d + d = (c • y + c • y) - (y+y) := by dsimp [d]; abel
          _ = 0 := sub_eq_zero.mpr on
      have fixed := twoTorsion_scalar_fixed e c period hp large d two
      have translate (r : ℕ) : c^r • y = y + r • d := by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ',mul_smul,ih,smul_add,smul_comm c r,fixed,succ_nsmul]
          dsimp only [d]
          abel
      have killed : p • d = 0 := by
        have eq := translate p
        rw [period,one_smul] at eq
        exact (add_eq_left.mp eq.symm)
      have cop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h ↦ odd (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one))
      have order := Nat.eq_one_of_dvd_coprimes cop (addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed)
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show 2 • d = 0 by rwa [two_nsmul]))
      exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp order)
  apply fix n x
  apply e.injective
  rw [map_nsmul,map_zero]
  funext i
  exact ZModModule.char_nsmul_eq_zero (2^n) (e x i)

/-- The branch index may be the original finite set of positive-dimensional components. -/
theorem twoPowerFamily_character_fixed {k R M ι : Type} [Field k] [Fintype k] [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype ι] {n : ℕ} (e : M ≃+ (ι → ZMod (2^n)))
    (ψ : AddChar k R) (odd : ringChar k ≠ 2) (large : 2^Fintype.card ι < ringChar k)
    (a : k) (x : M) : ψ a • x = x := by
  let s := Fintype.equivFin ι
  let reindex : (ι → ZMod (2^n)) ≃+ (Fin (Fintype.card ι) → ZMod (2^n)) := {
    toFun := fun f i ↦ f (s.symm i)
    invFun := fun f j ↦ f (s j)
    left_inv := fun f ↦ funext fun j ↦ congrArg f (s.symm_apply_apply j)
    right_inv := fun f ↦ funext fun i ↦ congrArg f (s.apply_symm_apply i)
    map_add' := fun _ _ ↦ rfl }
  exact twoPowerProduct_character_fixed (e.trans reindex) ψ odd large a x

end DimensionGrowth
