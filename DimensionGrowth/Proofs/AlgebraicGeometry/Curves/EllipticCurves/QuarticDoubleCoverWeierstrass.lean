/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular
import Mathlib.Tactic

/-! A monic quartic double cover in odd characteristic. Completing the square
at infinity gives an integral Weierstrass equation over the original field.
The point-count comparison retains the whole exceptional fibre of the change
of variables, including when the quartic is a perfect square. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth

/-- The quartic is `(x² + A x + B)² - L x - M`. -/
structure QuarticDoubleCover (R : Type*) where
  A : R
  B : R
  L : R
  M : R

namespace QuarticDoubleCover
variable {R : Type*} [CommRing R] (D : QuarticDoubleCover R)

def quadratic (x : R) := x^2 + D.A*x + D.B

def value (x : R) := D.quadratic x ^ 2 - D.L*x - D.M

def slope (x : R) := 2*D.quadratic x*(2*x + D.A) - D.L

def curve : WeierstrassCurve R :=
  ⟨0, D.A^2 - 4*D.B, 0, 4*D.M - 2*D.A*D.L, D.L^2⟩

private def chartEquation (x u : R) :=
  u^2 - 4*u*D.quadratic x + 4*(D.L*x + D.M)

private def rhs (u : R) :=
  u^3 + (D.A^2 - 4*D.B)*u^2 + (4*D.M - 2*D.A*D.L)*u + D.L^2

private def rhsSlope (u : R) :=
  3*u^2 + 2*(D.A^2 - 4*D.B)*u + (4*D.M - 2*D.A*D.L)

private theorem equation (u v : R) : D.curve.toAffine.Equation u v ↔ v^2 = D.rhs u := by
  simp [WeierstrassCurve.Affine.equation_iff, curve, rhs]

private theorem chart_identity (x u : R) :
    (u*(2*x + D.A) - D.L)^2 - D.rhs u = -u*D.chartEquation x u := by
  unfold rhs chartEquation quadratic
  ring

private theorem chart_derivative (x u : R) :
    D.rhsSlope u = 2*(2*x + D.A)*(u*(2*x + D.A) - D.L) +
      D.chartEquation x u + u*(2*u - 4*D.quadratic x) := by
  unfold rhsSlope chartEquation quadratic
  ring

section Field
variable {k : Type*} [Field k] (D : QuarticDoubleCover k) [NeZero (2:k)]

private theorem four_ne : (4:k) ≠ 0 := by
  exact (show (4:k)=2*2 from by ring) ▸ mul_ne_zero (NeZero.ne _) (NeZero.ne _)

private theorem chart_equiv (x v : k) :
    D.chartEquation x (2*(v + D.quadratic x)) = 0 ↔ v^2 = D.value x := by
  have eq : D.chartEquation x (2*(v + D.quadratic x)) = 4*(v^2 - D.value x) := by
    unfold chartEquation value
    ring
  rw [eq, mul_eq_zero, or_iff_right (four_ne (k:=k)), sub_eq_zero]

/-- The double cover has a multiple root over an algebraically closed field
exactly when the associated Weierstrass equation is singular. -/
theorem discriminant_eq_zero_iff [IsAlgClosed k] :
    D.curve.Δ = 0 ↔ ∃ x : k, D.value x = 0 ∧ D.slope x = 0 := by
  rw [WeierstrassCurve.Affine.Δ_eq_zero_iff_exists_isSingular D.curve.toAffine]
  have sing (u v : k) : D.curve.toAffine.IsSingular u v ↔
      v^2 = D.rhs u ∧ D.rhsSlope u = 0 ∧ v = 0 := by
    rw [WeierstrassCurve.Affine.isSingular_iff', D.equation]
    simp only [curve, rhsSlope, zero_mul, zero_sub, neg_eq_zero, add_zero,
      mul_eq_zero, or_iff_right (NeZero.ne (2:k))]
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨on,hder,rfl⟩ := (sing u v).mp h
    by_cases hu : u = 0
    · subst u
      have l : D.L = 0 := by simpa [rhs] using on.symm
      have m : D.M = 0 := by simpa [rhsSlope, l, four_ne (k:=k)] using hder
      obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (D.A^2 - 4*D.B) (by decide : 0<2)
      let x := (r-D.A)/2
      have root : D.quadratic x = 0 := by
        unfold quadratic x
        field_simp
        linear_combination hr
      exact ⟨x, by simp [value, root, l, m], by simp [slope, root, l]⟩
    · let x := (D.L/u - D.A)/2
      have lin : u*(2*x + D.A) - D.L = 0 := by dsimp [x]; field_simp; ring
      have chart := D.chart_identity x u
      rw [lin, ← on] at chart
      have zero : D.chartEquation x u = 0 := by simpa [hu] using chart.symm
      have der := D.chart_derivative x u
      rw [lin, zero, hder] at der
      have du : 2*u - 4*D.quadratic x = 0 := by simpa [hu] using der.symm
      have eu : u = 2*D.quadratic x := by
        apply mul_left_cancel₀ (NeZero.ne (2:k))
        linear_combination du
      rw [eu] at zero lin
      have v := (D.chart_equiv x 0).mp (by simpa using zero)
      exact ⟨x, by simpa using v.symm, by simpa [slope] using lin⟩
  · rintro ⟨x,on,der⟩
    let u := 2*D.quadratic x
    have zero : D.chartEquation x u = 0 := by
      simpa [u] using (D.chart_equiv x 0).mpr (by simp [on])
    have lin : u*(2*x + D.A) - D.L = 0 := der
    have h := D.chart_identity x u
    have hd := D.chart_derivative x u
    refine ⟨u,0,(sing u 0).mpr ⟨?_,?_,rfl⟩⟩
    · rw [lin, zero] at h
      linear_combination h
    · rw [lin, zero] at hd
      rw [hd]
      dsimp [u]
      ring

/-- Equality on the affine point counts plus the points at infinity. When
the quartic is the square of its quadratic part there is one extra copy of
the entire base field on the double cover. -/
theorem pointCount [Fintype k] :
    (Finset.univ.filter fun z : k × k ↦ z.2^2 = D.value z.1).card + 2 =
      D.curve.pointCount + (if D.L = 0 ∧ D.M = 0 then Fintype.card k else 0) := by
  let a (u : k) := ∑ x : k, if D.chartEquation x u = 0 then 1 else 0
  let b (u : k) := ∑ y : k, if D.curve.toAffine.Equation u y then 1 else 0
  have original : (Finset.univ.filter fun z : k × k ↦ z.2^2 = D.value z.1).card = ∑ u : k, a u := by
    dsimp only [a]
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm (f:=fun u x ↦
      if D.chartEquation x u = 0 then (1:ℕ) else 0)]
    apply Finset.sum_congr rfl fun x _ ↦ ?_
    let e : k ≃ k := (Equiv.addRight (D.quadratic x)).trans (Equiv.mulLeft₀ 2 (NeZero.ne _))
    rw [← e.sum_comp (fun u ↦ if D.chartEquation x u = 0 then (1:ℕ) else 0)]
    exact Finset.sum_congr rfl fun v _ ↦ if_congr (D.chart_equiv x v).symm rfl rfl
  have elliptic : D.curve.pointCount = (∑ u : k, b u) + 1 := by
    rw [WeierstrassCurve.pointCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter, Fintype.sum_prod_type]
  have same (u : k) (hu : u ≠ 0) : a u = b u := by
    let e : k ≃ k := (((Equiv.mulLeft₀ 2 (NeZero.ne _)).trans (Equiv.addRight D.A)).trans
      (Equiv.mulLeft₀ u hu)).trans (Equiv.subRight D.L)
    unfold a b
    rw [← e.sum_comp (fun y ↦ if D.curve.toAffine.Equation u y then (1:ℕ) else 0)]
    apply Finset.sum_congr rfl fun x _ ↦ if_congr ?_ rfl rfl
    rw [D.equation, ← sub_eq_zero (a:=(e x)^2) (b:=D.rhs u)]
    change _ ↔ (u*(2*x + D.A) - D.L)^2 - D.rhs u = 0
    rw [D.chart_identity]
    simp [hu]
  have other : (∑ u ∈ Finset.univ.erase 0, a u) = ∑ u ∈ Finset.univ.erase 0, b u :=
    Finset.sum_congr rfl fun u hu ↦ same u (Finset.ne_of_mem_erase hu)
  rw [original, elliptic, ← Finset.sum_erase_add _ a (Finset.mem_univ (0:k)),
    ← Finset.sum_erase_add _ b (Finset.mem_univ (0:k)), other]
  have a0 : a 0 = ∑ x : k, if D.L*x + D.M = 0 then (1:ℕ) else 0 := by
    simp [a, chartEquation, four_ne (k:=k)]
  have b0 : b 0 = ∑ y : k, if y = D.L ∨ y = -D.L then (1:ℕ) else 0 := by
    simp [b, D.equation, rhs, sq_eq_sq_iff_eq_or_eq_neg]
  rw [a0, b0]
  by_cases l : D.L = 0
  · by_cases m : D.M = 0 <;> simp [l, m] <;> try omega
  · have roots (x : k) : D.L*x + D.M = 0 ↔ x = -D.M/D.L := by
      rw [eq_div_iff l]
      constructor <;> intro eq <;> linear_combination eq
    have distinct : D.L ≠ -D.L := by
      intro eq
      exact (mul_ne_zero (NeZero.ne (2:k)) l) (by linear_combination eq)
    have one (y : k) : (if y = D.L ∨ y = -D.L then (1:ℕ) else 0) =
        (if y = D.L then 1 else 0) + (if y = -D.L then 1 else 0) := by
      by_cases h : y = D.L
      · simp [h, distinct]
      · simp [h]
    simp [roots, one, Finset.sum_add_distrib, l]

end Field
end QuarticDoubleCover
end DimensionGrowth
