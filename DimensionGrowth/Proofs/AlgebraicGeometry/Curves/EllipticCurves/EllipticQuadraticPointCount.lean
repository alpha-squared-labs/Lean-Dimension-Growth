/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanQuadraticLift
import Mathlib.GroupTheory.Index

/-! Descent of an elliptic point from a quadratic finite field. The
difference between a point and its conjugate is anti-invariant. Counting
the kernel and bounding the image gives the inequality needed for the
Hasse estimate without assuming surjectivity of a Lang map. -/

@[expose] public noncomputable section
open WeierstrassCurve
open scoped Classical
namespace DimensionGrowth.EllipticQuadraticPointCount

def curve {R : Type} [CommRing R] (a b c : R) : WeierstrassCurve R := ⟨0,a,0,b,c⟩

def rhs {R : Type} [CommRing R] (a b c x : R) := x^3 + a*x^2 + b*x + c

/-- Affine points on `γy² = x³ + ax² + bx + c`. -/
def affinePoints {k : Type} [Field k] (a b c γ : k) := {z : k × k // γ*z.2^2 = rhs a b c z.1}

instance {k : Type} [Field k] [Finite k] (a b c γ : k) : Finite (affinePoints a b c γ) :=
  inferInstanceAs (Finite {z : k × k // γ*z.2^2 = rhs a b c z.1})

variable {k : Type} [Field k]

theorem pointCount (a b c : k) :
    (curve a b c).pointCount = Nat.card (affinePoints a b c 1) + 1 := by
  rw [WeierstrassCurve.pointCount_def]
  congr 1
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun z ↦ by simp [Affine.equation_iff, curve, rhs]

section Coordinates
variable (τ : k) [Fact (¬ IsSquare τ)] [NeZero (2:k)]
local notation "E" => QuadraticAlgebra k τ 0
local notation "ι" => algebraMap k E

private def ordinate (anti : Bool) (b : k) : E := if anti then ⟨0,b⟩ else ⟨b,0⟩

private def readOrdinate (anti : Bool) (y : E) : k := if anti then y.im else y.re

private def multiplier (anti : Bool) : k := if anti then τ else 1

omit [Fact (¬ IsSquare τ)] in
private theorem fixed (z : E) : star z = z ↔ z.im = 0 := by
  rw [QuadraticAlgebra.ext_iff]
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero,
    true_and]
  constructor
  · intro eq
    exact (mul_eq_zero.mp (show 2*z.im = 0 by linear_combination -eq)).resolve_left (NeZero.ne _)
  · intro h
    simp [h]

omit [Fact (¬ IsSquare τ)] in
private theorem antiFixed (z : E) : star z = -z ↔ z.re = 0 := by
  rw [QuadraticAlgebra.ext_iff]
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg, zero_mul, add_zero, and_true]
  constructor
  · intro eq
    exact (mul_eq_zero.mp (show 2*z.re = 0 by linear_combination eq)).resolve_left (NeZero.ne _)
  · intro h
    simp [h]

omit [NeZero (2:k)] in
private theorem ordinate_onCurve (a b c : k) (anti : Bool) (x y : k) :
    ((curve a b c).baseChange E).toAffine.Equation (ι x) (ordinate τ anti y) ↔
      multiplier τ anti*y^2 = rhs a b c x := by
  have sq : (ordinate τ anti y)^2 = ι (multiplier τ anti*y^2) := by
    cases anti <;> apply QuadraticAlgebra.ext <;>
      simp only [ordinate, multiplier, Bool.false_eq_true, ite_false, ite_true, pow_two,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_eq,
        QuadraticAlgebra.re_C, QuadraticAlgebra.im_C] <;> ring
  rw [Affine.equation_iff]
  change _^2 + ι 0*_ * _ + ι 0*_ = (ι x)^3 + ι a*(ι x)^2 + ι b*ι x + ι c ↔ _
  simp only [map_zero, zero_mul, add_zero, sq, ← map_pow, ← map_mul, ← map_add]
  exact (ι).injective.eq_iff

private def conjugation (a b c : k) :
    ((curve a b c).baseChange E).toAffine.Point →+ ((curve a b c).baseChange E).toAffine.Point :=
  Affine.Point.map (W':=(curve a b c).toAffine) QuadraticAlgebra.starAlgEquiv.toAlgHom

omit [NeZero (2:k)] in
private theorem conjugate_twice (a b c : k) (P : ((curve a b c).baseChange E).toAffine.Point) :
    conjugation τ a b c (conjugation τ a b c P) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [conjugation, Affine.Point.map_some, AlgEquiv.coe_toAlgHom,
      QuadraticAlgebra.starAlgEquiv_apply, star_star]

private theorem sign_some (a b c : k) (anti : Bool) (x y : E)
    (h : ((curve a b c).baseChange E).toAffine.Nonsingular x y) :
    let P := Affine.Point.some x y h
    conjugation τ a b c P = (if anti then -P else P) ↔
      x.im = 0 ∧ (if anti then y.re = 0 else y.im = 0) := by
  cases anti
  · change Affine.Point.some (star x) (star y) _ = Affine.Point.some x y h ↔ x.im=0 ∧ y.im=0
    erw [Affine.Point.some.injEq (star x) (star y) _ x y h]
    rw [fixed, fixed]
  · change Affine.Point.some (star x) (star y) _ = -Affine.Point.some x y h ↔ x.im=0 ∧ y.re=0
    rw [Affine.Point.neg_some]
    erw [Affine.Point.some.injEq (star x) (star y) _ x _ _]
    have ny : ((curve a b c).baseChange E).toAffine.negY x y = -y := by
      change -y - ι 0*x - ι 0 = -y
      simp
    rw [ny,fixed,antiFixed]

private theorem sign_card [Fintype k] (a b c : k) [(curve a b c).IsElliptic] (anti : Bool) :
    let G := ((curve a b c).baseChange E).toAffine.Point
    Nat.card {P : G // conjugation τ a b c P = (if anti then -P else P)} =
      Nat.card (affinePoints a b c (multiplier τ anti)) + 1 := by
  let W := (curve a b c).baseChange E
  let P (x : W.toAffine.Point) := conjugation τ a b c x = (if anti then -x else x)
  have : W.toAffine.IsElliptic := inferInstanceAs (((curve a b c).map ι).IsElliptic)
  have origin : P .zero := by
    change conjugation τ a b c 0 = (if anti then -(0:W.toAffine.Point) else 0)
    simp
  have e := W.toAffine.nonsingularPointEquivSubtype (p:=P) origin
  let T := {xy : E × E // ∃ h : W.toAffine.Nonsingular xy.1 xy.2, P (.some xy.1 xy.2 h)}
  let eval (s : affinePoints a b c (multiplier τ anti)) : E × E :=
    (ι s.val.1, ordinate τ anti s.val.2)
  have belongs (s : affinePoints a b c (multiplier τ anti)) :
      ∃ h : W.toAffine.Nonsingular (eval s).1 (eval s).2, P (.some _ _ h) := by
    have h := W.toAffine.equation_iff_nonsingular.mp ((ordinate_onCurve τ a b c anti _ _).mpr s.property)
    refine ⟨h,(sign_some τ a b c anti _ _ h).mpr ?_⟩
    cases anti <;> exact ⟨rfl,rfl⟩
  let f (s : affinePoints a b c (multiplier τ anti)) : T := ⟨eval s,belongs s⟩
  have bij : Function.Bijective f := by
    constructor
    · intro s t eq
      have pair := congrArg Subtype.val eq
      have x := (ι).injective (congrArg Prod.fst pair)
      have y := congrArg (fun z : E × E ↦ readOrdinate τ anti z.2) pair
      apply Subtype.ext
      apply Prod.ext x
      cases anti <;> simpa [f, eval, readOrdinate, ordinate] using y
    · rintro ⟨⟨x,y⟩,h,on⟩
      obtain ⟨hx,hy⟩ := (sign_some τ a b c anti x y h).mp on
      have xeq : ι x.re = x := QuadraticAlgebra.ext rfl hx.symm
      have yeq : ordinate τ anti (readOrdinate τ anti y) = y := by
        cases anti <;> simp_all [ordinate, readOrdinate, QuadraticAlgebra.ext_iff]
      have sol := h.1
      rw [← xeq, ← yeq] at sol
      refine ⟨⟨(x.re,readOrdinate τ anti y),(ordinate_onCurve τ a b c anti ..).mp sol⟩,?_⟩
      exact Subtype.ext (Prod.ext xeq yeq)
  change Nat.card {p : W.toAffine.Point // P p} = _
  rw [Nat.card_congr e]
  change Nat.card (Option T) = _
  rw [Nat.card_congr (Equiv.ofBijective f bij).symm.optionCongr, Finite.card_option]

private theorem pointGroup_bound (G : Type*) [AddCommGroup G] [Finite G] (s : G →+ G)
    (invol : ∀ P, s (s P) = P) :
    Nat.card G ≤ Nat.card {P : G // s P = P} * Nat.card {P : G // s P = -P} := by
  let f := s - AddMonoidHom.id G
  have eq : Nat.card f.ker = Nat.card {P : G // s P = P} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun P ↦ by simp [f, AddMonoidHom.mem_ker, sub_eq_zero]
  have bound : Nat.card f.range ≤ Nat.card {P : G // s P = -P} := by
    have anti (P : f.range) : s P.val = -P.val := by
      obtain ⟨Q,hQ⟩ := P.property
      rw [←hQ]
      simp [f, invol, neg_sub]
    exact Nat.card_le_card_of_injective (fun P : f.range ↦ (⟨P.val,anti P⟩ : {x : G // s x = -x}))
      fun _ _ e ↦ Subtype.ext (congrArg (fun z : {x : G // s x = -x} ↦ z.val) e)
  rw [← AddSubgroup.card_ker_mul_card_range f,eq]
  exact Nat.mul_le_mul_left _ bound

/-- The quadratic extension count is bounded by the product of the split
and nonsplit quadratic-cover counts over the base. -/
theorem extension_le_product [Fintype k] (a b c : k) [(curve a b c).IsElliptic] :
    ((curve a b c).baseChange E).pointCount ≤ (curve a b c).pointCount * (Nat.card (affinePoints a b c τ) + 1) := by
  let : Fintype E := Fintype.ofEquiv (k × k) (QuadraticAlgebra.equivProd τ 0).symm
  let W := (curve a b c).baseChange E
  have : W.toAffine.IsElliptic := inferInstanceAs (((curve a b c).map ι).IsElliptic)
  have : Finite W.toAffine.Point := Finite.of_injective (β:=Option {z : E × E // W.toAffine.Equation z.1 z.2})
    (fun p ↦ (W.toAffine.pointEquiv p : Option {z : E × E // W.toAffine.Equation z.1 z.2}))
    W.toAffine.pointEquiv.injective
  have lower := pointGroup_bound W.toAffine.Point (conjugation τ a b c) (conjugate_twice τ a b c)
  have s := sign_card τ a b c false
  have n := sign_card τ a b c true
  simp only [multiplier, Bool.false_eq_true, ite_false, ite_true] at s n
  rw [WeierstrassCurve.pointCount_eq_card_point, pointCount, ← s, ← n]
  exact lower

end Coordinates
end DimensionGrowth.EllipticQuadraticPointCount
