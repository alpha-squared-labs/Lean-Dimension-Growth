/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-! An odd-order character over a ring of bounded binary exponent
remains nontrivial upon reduction modulo two. -/

public section
namespace DimensionGrowth.Katz
variable {R : Type} [CommRing R]

theorem binaryRingHom_unique {S : Type} [CommRing S] [CharP S 2] (f g : ℤ_[2] →+* S) : f = g := by
  ext z
  have approx (h : ℤ_[2] →+* S) : h z = (z.appr 1 : S) := by
    obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec (p := 2) 1 z)
    have e := congrArg h hd
    have two : (2:S) = 0 := CharP.cast_eq_zero S 2
    simpa only [map_sub,map_natCast,map_mul,map_pow,Nat.cast_ofNat,map_ofNat,two,pow_one,zero_mul,sub_eq_zero] using e
  exact (approx f).trans (approx g).symm

private theorem twoPower_dvd_sub_one (u : R) (h : 2 ∣ u-1) (n : ℕ) :
    (2:R)^(n+1) ∣ u^(2^n)-1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    have eq : u^(2^n) = 1 + (2:R)^(n+1)*y := by rw [← hy]; ring
    use y*(1+2^n*y)
    rw [pow_succ (2:ℕ) n,pow_mul,eq,pow_succ (2:R) (n+1),pow_succ (2:R) n]
    ring

/-- Reduction is injective on the test for triviality for characters
of an additive group killed by an odd integer. -/
theorem binaryResidueCharacter_ne_one {A : Type} [AddCommGroup A] (p : ℕ) (odd : p.Coprime 2)
    (torsion : ∀ x : A, p • x = 0) (a : ℕ) (ann : (2:R)^a = 0) (θ : AddChar A R) (nt : θ ≠ 1) :
    (Ideal.Quotient.mk (Ideal.span ({(2:R)} : Set R))).toMonoidHom.compAddChar θ ≠ 1 := by
  intro eq
  apply nt
  ext x
  let q := Ideal.Quotient.mk (Ideal.span ({(2:R)} : Set R))
  have ux : q (θ x) = 1 := congrArg (fun χ : AddChar A _ ↦ χ x) eq
  have mem : θ x - 1 ∈ Ideal.span ({(2:R)} : Set R) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (show q (θ x-1) = 0 by rw [map_sub,ux,map_one,sub_self])
  have div := twoPower_dvd_sub_one (θ x) (Ideal.mem_span_singleton.mp mem) a
  rw [pow_succ,ann,zero_mul,zero_dvd_iff,sub_eq_zero] at div
  have hpow : (θ x)^p = 1 := by rw [← θ.map_nsmul_eq_pow,torsion,θ.map_zero_eq_one]
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_of_pow_eq_one div)
  rw [(odd.pow_right a).gcd_eq_one] at d
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)

end DimensionGrowth.Katz
