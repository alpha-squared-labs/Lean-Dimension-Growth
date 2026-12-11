/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricCounting
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! The nonzero binary norm fibres of a quadratic block in the count for cones over cubic fivefolds.
The coefficients specialize in the ground number field and may vary
with the parameter. The counting constant is independent of them. -/

@[expose] public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

def affineBinaryValue {R : Type*} [CommRing R] (q : Vec R 6) (x y : R) : R :=
  q 0*x^2+q 1*x*y+q 2*y^2+q 3*x+q 4*y+q 5

def affineBinaryDiscriminant {R : Type*} [CommRing R] (q : Vec R 6) : R := q 1^2-4*q 0*q 2

def affineBinaryCritical {R : Type*} [CommRing R] (q : Vec R 6) : R :=
  (2*q 0*q 4-q 1*q 3)^2+affineBinaryDiscriminant q*(4*q 0*q 5-q 3^2)

/-- Completing the binary quadratic with no division. This identity holds
before specialization and also identifies the exceptional level. -/
theorem affineBinary_normIdentity {R : Type*} [CommRing R] (q : Vec R 6) (x y : R) :
    (affineBinaryDiscriminant q*y-(2*q 0*q 4-q 1*q 3))^2 -
      affineBinaryDiscriminant q*(2*q 0*x+q 1*y+q 3)^2 =
      affineBinaryCritical q-4*q 0*affineBinaryDiscriminant q*affineBinaryValue q x y := by
  unfold affineBinaryCritical affineBinaryDiscriminant affineBinaryValue
  ring

/-- Fixed degree fields, integral conic coefficients and variables of
house at most T. Both the discriminant and the shifted norm level must
be nonzero. The leading square is a pivot for the injective change of variables. -/
theorem regularBinaryConic_houseCount (D : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
      ∀ (q : Vec K 6) (T : ℝ), 2 ≤ T → (∀ i, HouseBound (q i) T) →
      q 0 ≠ 0 → affineBinaryDiscriminant q ≠ 0 → affineBinaryCritical q ≠ 0 →
      CardBound {p : K × K | affineBinaryValue q p.1 p.2 = 0 ∧ HouseBound p.1 T ∧ HouseBound p.2 T}
        (C*T^η) := by
  classical
  obtain ⟨C,hC,count⟩ := binaryNormHouse_bound D (ε := η/6) (by positivity)
  refine ⟨C,hC,?_⟩
  intro K _ _ degree q T hT coeff ha hd hm
  have tp : 0 < T := by linarith
  have one : 1 ≤ T := by linarith
  have tp3 := pow_nonneg tp.le 3
  have two := HouseBound.natCast (K := K) 2
  have four := HouseBound.natCast (K := K) 4
  have boundD : HouseBound (affineBinaryDiscriminant q) (5*T^2) := by
    unfold affineBinaryDiscriminant
    rw [sq]
    exact (((coeff 1).mul (coeff 1)).sub ((four.mul (coeff 0)).mul (coeff 2))).mono (by norm_num; nlinarith)
  have boundH : HouseBound (2*q 0*q 4-q 1*q 3) (3*T^2) :=
    ((((two.mul (coeff 0)).mul (coeff 4)).sub ((coeff 1).mul (coeff 3)))).mono (by norm_num; nlinarith)
  have high : 8*T^3 ≤ T^6 := by
    have eight : (8:ℝ) ≤ T^3 := (by norm_num : (8:ℝ) = 2^3) ▸ pow_le_pow_left₀ (by norm_num) hT 3
    calc
      _ ≤ T^3*T^3 := mul_le_mul_of_nonneg_right eight tp3
      _ = _ := by ring
  have tt : T^2 ≤ T^3 := pow_le_pow_right₀ one (by decide)
  have t3 : T ≤ T^3 := by simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 3)
  let U (p : K × K) := affineBinaryDiscriminant q*p.2-(2*q 0*q 4-q 1*q 3)
  let V (p : K × K) := 2*q 0*p.1+q 1*p.2+q 3
  have reg (p : K × K) (x : HouseBound p.1 T) (y : HouseBound p.2 T) :
      HouseBound (U p) (T^6) ∧ HouseBound (V p) (T^6) := by
    constructor
    · exact ((boundD.mul y).sub boundH).mono (by nlinarith)
    · have ax := (two.mul (coeff 0)).mul x
      have bound := (ax.add ((coeff 1).mul y)).add (coeff 3)
      exact bound.mono (by norm_num; nlinarith)
  have hmInt : IsIntegral ℤ (affineBinaryCritical q) := by
    unfold affineBinaryCritical
    have k := ((four.1.mul (coeff 0).1).mul (coeff 5).1).sub ((coeff 3).1.pow 2)
    exact (boundH.1.pow 2).add (boundD.1.mul k)
  have bigT : 2 ≤ T^6 := by linarith
  have solutions := count K degree (T^6) bigT (affineBinaryDiscriminant q) (affineBinaryCritical q)
    hd hm (boundD.mono (by linarith)) hmInt
  let S := {p : K × K | affineBinaryValue q p.1 p.2 = 0 ∧ HouseBound p.1 T ∧ HouseBound p.2 T}
  let f (p : K × K) := (U p,V p)
  have maps (p) (hp : p ∈ S) : f p ∈ {z : K × K | z.1^2-affineBinaryDiscriminant q*z.2^2 =
      affineBinaryCritical q ∧ HouseBound z.1 (T^6) ∧ HouseBound z.2 (T^6)} := by
    exact ⟨(affineBinary_normIdentity q p.1 p.2).trans (by rw [hp.1,mul_zero,sub_zero]),reg p hp.2.1 hp.2.2⟩
  have inject : Function.Injective f := by
    intro p p' eq
    have hU : U p = U p' := congrArg Prod.fst eq
    have hV : V p = V p' := congrArg Prod.snd eq
    have y : p.2 = p'.2 := mul_left_cancel₀ hd (sub_left_inj.mp hU)
    change 2*q 0*p.1+q 1*p.2+q 3 = 2*q 0*p'.1+q 1*p'.2+q 3 at hV
    rw [y] at hV
    exact Prod.ext (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) ha)
      (add_right_cancel (add_right_cancel hV))) y
  refine ⟨Set.Finite.of_injOn maps inject.injOn solutions.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn f maps inject.injOn solutions.1)).trans (solutions.2.trans_eq ?_)⟩
  rw [← Real.rpow_natCast T 6,← Real.rpow_mul tp.le]
  congr 2
  push_cast
  ring

end DimensionGrowth
