/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierArtinSchreierMarkedPullback
import Mathlib.Data.Int.GCD

/-! At a tame branch with equation (x^m=1/t), write (z=1/y) on
the additive cover (t=y^q-y). On extracting the unit root
(b^m=1-z^{q-1}), the normalization coordinate on the punctured chart
is defined over every test algebra by Bézout. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Fourier
set_option autoImplicit false

private theorem units_coprime_parameter {G : Type*} [CommGroup G] {m q : ℕ} (cop : m.Coprime q)
    (z v : G) (eqn : z^q=v^m) : ∃! w : G, w^m=z ∧ w^q=v := by
  let a := Nat.gcdA m q
  let c := Nat.gcdB m q
  have bez : (m:ℤ)*a+(q:ℤ)*c=1 := (Nat.gcd_eq_gcd_ab m q).symm.trans (by rw [cop.gcd_eq_one]; rfl)
  have calcPow (u : G) (n : ℕ) (e : ℤ) : (u^e)^n=(u^n)^e := by
    rw [← zpow_natCast, ← zpow_natCast u, ← zpow_mul, ← zpow_mul, mul_comm]
  have recover (u : G) : (u^m)^a*(u^q)^c = u := by
    rw [← zpow_natCast, ← zpow_natCast u, ← zpow_mul, ← zpow_mul, ← zpow_add,bez,zpow_one]
  refine ⟨z^a*v^c, ⟨?_,?_⟩,?_⟩
  · rw [mul_pow,calcPow,calcPow,←eqn,recover]
  · rw [mul_pow,calcPow,calcPow,eqn,recover]
  · rintro u ⟨rfl,rfl⟩
    exact (recover u).symm

variable {B : Type*} [CommRing B] {m q : ℕ}

/-- The punctured tame and additive equations in inverse coordinates,
over an arbitrary commutative test ring. -/
theorem additiveInfinity_fraction (x z : Bˣ) (pos : 0 < q) :
    (↑(x⁻¹) : B)^m = (↑(z⁻¹) : B)^q - ↑(z⁻¹) ↔
      (x:B)^m*(1-(z:B)^(q-1))=(z:B)^q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  simp only [Nat.succ_sub_one]
  have u : IsUnit ((x:B)^m*(z:B)^(n+1)) := (x.isUnit.pow m).mul (z.isUnit.pow _)
  rw [← u.mul_right_inj]
  have hx : (x:B)^m*(↑(x⁻¹):B)^m=1 := by rw [←mul_pow,Units.mul_inv,one_pow]
  have hz : (z:B)^(n+1)*(↑(z⁻¹):B)^(n+1)=1 := by rw [←mul_pow,Units.mul_inv,one_pow]
  have hz' : (z:B)^(n+1)*(↑(z⁻¹):B)=(z:B)^n := by rw [pow_succ,mul_assoc,Units.mul_inv,mul_one]
  rw [mul_sub, mul_right_comm _ _ ((↑(x⁻¹):B)^m), hx, one_mul, mul_assoc, hz,
    mul_one, mul_assoc, hz',mul_sub,mul_one,eq_comm]

/-- After extracting the unit root (b), the actual punctured Kummer
and Artin–Schreier equations have a unique coordinate (w) with
(z=w^m) and (x=w^q/b), over arbitrary test rings. -/
theorem additiveInfinity_puncturedChart (cop : m.Coprime q) (pos : 0 < q) (x z b : Bˣ)
    (unitEq : (b:B)^m=1-(z:B)^(q-1)) :
    (↑(x⁻¹):B)^m=(↑(z⁻¹):B)^q-↑(z⁻¹) ↔ ∃! w : Bˣ, w^m=z ∧ w^q=x*b := by
  rw [additiveInfinity_fraction x z pos,← unitEq,← mul_pow]
  constructor
  · intro eqn
    exact units_coprime_parameter cop z (x*b) (Units.ext eqn.symm)
  · rintro ⟨w,⟨hz,hx⟩,_⟩
    change (↑((x*b)^m) : B) = (↑(z^q) : B)
    rw [← hx,← hz,← pow_mul,← pow_mul,Nat.mul_comm]

end DimensionGrowth.Fourier
