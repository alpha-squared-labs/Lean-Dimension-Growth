/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputRootCover

/-! The reciprocal cover at frequency minus one over the affine input line.
The inverse coordinate identifies its compactification with a principal
open of the line in the root coordinate. -/
public noncomputable section
open Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [CommRing k] (q : ℕ) (hq : 2 ≤ q)
local notation "A" => Polynomial k
local notation "D" => (1-Polynomial.X^(q-1) : Polynomial k)
local notation "V" => Localization.Away (D)
local notation "P" => infinityFinitePolynomial q (Polynomial.X : Polynomial k) (-1 : (Polynomial k)ˣ)
local notation "B" => AdjoinRoot (P)
local notation "t" => AdjoinRoot.root (P)
local notation "ξ" => AdjoinRoot.of (P) (Polynomial.X : Polynomial k)
local notation "m" => algebraMap (A) (V)
local notation "v" => (m) Polynomial.X
local notation "a" => IsLocalization.Away.invSelf (S := (V)) (D)
local notation "z" => (-((v)^q)*(a))
local notation "u" => eval₂RingHom ((AdjoinRoot.of (P)).comp C) (t)
local notation "e" => eval₂RingHom ((m).comp C) (z)

private theorem equationLine : (ξ) * (1-(t)^(q-1)) = -((t)^q) := by
  let pt := infinityFinitePoints q (Polynomial.X : Polynomial k) (-1 : (Polynomial k)ˣ) (AlgHom.id (A) (B))
  have h := pt.val.equation
  have ht : pt.val.t = (t) := infinityFinitePoints_t q _ _ _
  rw [ht,pt.property] at h
  change (ξ) * (1-(t)^(q-1)) = (t)^q * AdjoinRoot.of (P) (-(1 : Polynomial k)) at h
  simpa only [map_neg,map_one,mul_neg,mul_one] using h

private theorem evalDenom : (u) (D) = 1-(t)^(q-1) := by simp

include hq in
private theorem invertDenom : IsUnit ((u) (D)) := by
  rw [evalDenom]
  let pt := infinityFinitePoints q (Polynomial.X : Polynomial k) (-1 : (Polynomial k)ˣ) (AlgHom.id (A) (B))
  have ht : pt.val.t = (t) := infinityFinitePoints_t q _ _ _
  rw [← ht]
  exact infinityDenominator_unit hq pt.val

local notation "g" => IsLocalization.Away.lift (S := (V)) (D) (invertDenom k q hq)

private theorem evalRoot : (P).eval₂ (e) (v) = 0 := by
  have inv := IsLocalization.Away.mul_invSelf (S := (V)) (D)
  change (m) (D) * (a) = 1 at inv
  rw [map_sub,map_one,map_pow] at inv
  have negInv : (↑((-1 : (Polynomial k)ˣ)⁻¹) : Polynomial k) = -1 := rfl
  have mc : (e) ((Polynomial.X : Polynomial k) * (↑((-1 : (Polynomial k)ˣ)⁻¹) : Polynomial k)) = -(z) := by
    rw [negInv,map_mul,map_neg,map_one,mul_neg,mul_one,coe_eval₂RingHom,eval₂_X]
  simp only [infinityFinitePolynomial,eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,eval₂_one,mc]
  linear_combination -((v)^q) * inv

local notation "f" => AdjoinRoot.lift (e) (v) (evalRoot k q)

private theorem inverseBase : (g) (z) = (ξ) := by
  apply (invertDenom k q hq).mul_left_inj.mp
  have h := congrArg (g) (IsLocalization.Away.mul_invSelf (S := (V)) (D))
  rw [map_mul,map_one,IsLocalization.Away.lift_eq] at h
  rw [map_mul,map_neg,map_pow,IsLocalization.Away.lift_eq, mul_assoc, mul_comm ((g) (a)),h,mul_one]
  rw [evalDenom,equationLine]
  simp

include hq in
/-- The fixed-frequency compactification of the negative input twist over k[ξ]
is the principal open D(1-t^(q-1)) in the root line. -/
def frequencyShift_inputLineIso : (B) ≃+* (V) := by
  apply RingEquiv.ofRingHom (f) (g)
  · apply IsLocalization.ringHom_ext (Submonoid.powers (D))
    apply Polynomial.ringHom_ext
    · intro c
      change (f) ((g) ((m) (C c))) = (m) (C c)
      rw [IsLocalization.Away.lift_eq]
      simp only [coe_eval₂RingHom,eval₂_C,RingHom.comp_apply,AdjoinRoot.lift_of]
    · change (f) ((g) ((m) Polynomial.X)) = (m) Polynomial.X
      rw [IsLocalization.Away.lift_eq]
      simp
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change (g) ((f) (AdjoinRoot.of (P) (C c))) = AdjoinRoot.of (P) (C c)
        rw [AdjoinRoot.lift_of]
        simp only [coe_eval₂RingHom, eval₂_C,RingHom.comp_apply]
        rw [IsLocalization.Away.lift_eq]
        simp
      · change (g) ((f) (ξ)) = (ξ)
        rw [AdjoinRoot.lift_of]
        simpa using inverseBase k q hq
    · change (g) ((f) (t)) = (t)
      rw [AdjoinRoot.lift_root,IsLocalization.Away.lift_eq]
      simp

/-- The isomorphism sends the reciprocal input coordinate to the rational
function -t^q/(1-t^(q-1)). -/
theorem frequencyShift_inputLineIso_coordinate : frequencyShift_inputLineIso k q hq (ξ) = (z) := by
  change (f) (ξ) = (z)
  rw [AdjoinRoot.lift_of]
  simp

end DimensionGrowth.Fourier
