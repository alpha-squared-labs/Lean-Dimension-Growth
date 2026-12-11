/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticQuadraticPointCount
public import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.Algebra.CubicDiscriminant
import Mathlib.Tactic.ComputeDegree

/-! Finite étale coordinates for halving an affine point on an elliptic
curve in odd characteristic. A tangent at a half of (s,v) passes through
(s,-v). Its slope satisfies a monic quartic, including when v = 0. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs)
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R]

def cubic (a b c : R) : R[X] := X^3 + C a*X^2 + C b*X + C c

def tangent (a b s v : R) : R[X] :=
  (X^2 - C (3*s+a))^2 - 4*(C (3*s^2+2*a*s+b) + C (2*v)*X)

theorem cubic_degree [Nontrivial R] (a b c : R) :
    (cubic a b c).Monic ∧ (cubic a b c).natDegree = 3 := by
  have d : (cubic a b c).natDegree ≤ 3 := by unfold cubic; compute_degree
  have h : (cubic a b c).coeff 3 = 1 := by unfold cubic; compute_degree!
  have deg := natDegree_eq_of_le_of_coeff_ne_zero d (h.trans_ne one_ne_zero)
  exact ⟨by rwa [Monic, leadingCoeff, deg], deg⟩

theorem tangent_degree [Nontrivial R] (a b s v : R) :
    (tangent a b s v).Monic ∧ (tangent a b s v).natDegree = 4 := by
  have d : (tangent a b s v).natDegree ≤ 4 := by unfold tangent; compute_degree
  have h : (tangent a b s v).coeff 4 = 1 := by unfold tangent; compute_degree!
  have deg := natDegree_eq_of_le_of_coeff_ne_zero d (h.trans_ne one_ne_zero)
  exact ⟨by rwa [Monic, leadingCoeff, deg], deg⟩

private theorem disc_unit (a b c : R) (smooth : (curve a b c).IsElliptic) :
    IsUnit (_root_.Cubic.mk 1 a b c).discr := by
  have eq : (curve a b c).Δ = 16 * (_root_.Cubic.mk 1 a b c).discr := by
    simp only [curve, Δ, b₂, b₄, b₆, b₈, _root_.Cubic.discr]
    ring
  exact isUnit_of_dvd_unit (eq ▸ dvd_mul_left ..) smooth.isUnit

theorem cubic_map_eval {S : Type} [CommRing S] (φ : R →+* S) (a b c : R) (x : S) :
    (cubic a b c).eval₂ φ x = rhs (φ a) (φ b) (φ c) x := by
  simp [cubic, rhs]

theorem tangent_map_eval {S : Type} [CommRing S] (φ : R →+* S) (a b s v : R) (u : S) :
    (tangent a b s v).eval₂ φ u =
      (u^2 - (3*φ s+φ a))^2 - 4*(3*φ s^2+2*φ a*φ s+φ b+2*φ v*u) := by
  simp only [tangent, eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, eval₂_mul, eval₂_add,
    eval₂_ofNat, map_add, map_mul, map_pow, map_ofNat]

theorem map_curve {S : Type} [CommRing S] (φ : R →+* S) (a b c : R) :
    (curve a b c).map φ = curve (φ a) (φ b) (φ c) := by
  ext <;> simp [curve, WeierstrassCurve.map]

/-- The three nonidentity two-torsion points have a single finite étale
coordinate algebra. Its coordinate x has inverse different a unit. -/
theorem cubic_finiteEtale [Nontrivial R] (a b c : R) (smooth : (curve a b c).IsElliptic) :
    Algebra.Etale R (AdjoinRoot (cubic a b c)) ∧
    Nonempty (Module.Basis (Fin 3) R (AdjoinRoot (cubic a b c))) := by
  let P := cubic a b c
  let φ := AdjoinRoot.of P
  let x := AdjoinRoot.root P
  have smooth' : (curve (φ a) (φ b) (φ c)).IsElliptic := by rw [← map_curve]; infer_instance
  have zero : rhs (φ a) (φ b) (φ c) x = 0 :=
    (cubic_map_eval φ a b c x).symm.trans (AdjoinRoot.eval₂_root P)
  let D := 3*x^2+2*φ a*x+φ b
  have divides : D ∣ (_root_.Cubic.mk 1 (φ a) (φ b) (φ c)).discr :=
    TauCeti.Cubic.dvd_discr (x := x) (by change D ∣ rhs _ _ _ _; rw [zero]; exact dvd_zero _)
      (dvd_pow_self D (by decide : 2 ≠ 0))
  have deriv : AdjoinRoot.mk P P.derivative = D := by
    have pd : P.derivative = 3*X^2 + C a*(2*X) + C b := by
      dsimp only [P, cubic]
      simp [derivative_pow, map_ofNat] <;> ring
    rw [pd]
    simp only [D, φ, x, AdjoinRoot.root, map_add, map_mul, map_pow, AdjoinRoot.mk_C, map_ofNat]
    ring
  have sep := separable_iff_isUnit_mk_derivative.mpr
    (deriv ▸ isUnit_of_dvd_unit divides (disc_unit _ _ _ smooth'))
  obtain ⟨monic, deg⟩ := cubic_degree a b c
  exact ⟨monic.etale_adjoinRoot_iff.mpr sep, ⟨(AdjoinRoot.powerBasisAux' monic).reindex
    (finCongr deg)⟩⟩

/-- Reconstruction of the point of tangency. All identities are valid over
the base algebra, without assuming that the target's ordinate is a unit. -/
theorem tangent_coordinates (a b c s v u i : R) (half : 2*i=1)
    (onCurve : v^2 = rhs a b c s)
    (root : (u^2-(3*s+a))^2 = 4*(3*s^2+2*a*s+b+2*v*u)) :
    let z := i*(u^2-(3*s+a))
    let x := s+z
    let y := u*z-v
    y^2 = rhs a b c x ∧ 2*u*y = 3*x^2+2*a*x+b ∧
      4*u*(u^2-(3*s+a))-8*v = 8*y := by
  intro z x y
  have double : 2*z = u^2-(3*s+a) := by dsimp [z]; rw [← mul_assoc, half, one_mul]
  have sq : z^2 = 3*s^2+2*a*s+b+2*v*u := by
    rw [← double, mul_pow] at root
    have inv : i^2 * 4 = 1 := by linear_combination (2*i+1)*half
    linear_combination i^2 * root + (3*s^2+2*a*s+b+2*v*u-z^2)*inv
  dsimp only [x, y, rhs] at onCurve ⊢
  exact ⟨by linear_combination onCurve + z*sq - z^2*double,
    by linear_combination sq - 2*z*double, by linear_combination -4*u*double⟩

/-- Above any affine point, the algebra of the four tangent slopes is
finite étale and free of rank four. The derivative is eight times the
ordinate of the half; the discriminant identity makes this ordinate a unit. -/
theorem tangent_finiteEtale [Nontrivial R] (a b c s v i : R) (half : 2*i=1)
    (smooth : (curve a b c).IsElliptic) (onCurve : v^2 = rhs a b c s) :
    Algebra.Etale R (AdjoinRoot (tangent a b s v)) ∧
    Nonempty (Module.Basis (Fin 4) R (AdjoinRoot (tangent a b s v))) := by
  let P := tangent a b s v
  let φ := AdjoinRoot.of P
  let u := AdjoinRoot.root P
  have h₂ : 2*φ i=1 := by simpa only [map_mul, map_ofNat, map_one] using congrArg φ half
  have pt : φ v ^ 2 = rhs (φ a) (φ b) (φ c) (φ s) := by
    simpa only [rhs, map_mul, map_pow, map_add] using congrArg φ onCurve
  have r := (tangent_map_eval φ a b s v u).symm.trans (AdjoinRoot.eval₂_root P)
  have data := tangent_coordinates (φ a) (φ b) (φ c) (φ s) (φ v) u (φ i) h₂ pt (sub_eq_zero.mp r)
  let z := φ i*(u^2-(3*φ s+φ a))
  let x := φ s+z
  let y := u*z-φ v
  change y^2 = rhs (φ a) (φ b) (φ c) x ∧ 2*u*y = 3*x^2+2*φ a*x+φ b ∧ _ = 8*y at data
  have smooth' : (curve (φ a) (φ b) (φ c)).IsElliptic := by rw [← map_curve]; infer_instance
  have dy : y ∣ (_root_.Cubic.mk 1 (φ a) (φ b) (φ c)).discr := by
    apply TauCeti.Cubic.dvd_discr (x := x)
    · change y ∣ rhs _ _ _ _
      rw [← data.1]
      exact dvd_pow_self y (by decide : 2 ≠ 0)
    · rw [← data.2.1]
      exact dvd_trans (dvd_mul_left y _) (dvd_pow_self _ (by decide : 2 ≠ 0))
  have yunit := isUnit_of_dvd_unit dy (disc_unit _ _ _ smooth')
  have two : IsUnit (2 : AdjoinRoot P) := isUnit_iff_exists_inv.mpr ⟨_, h₂⟩
  have deriv : AdjoinRoot.mk P P.derivative = 4*u*(u^2-(3*φ s+φ a))-8*φ v := by
    have pd : P.derivative = 4*X*(X^2 - C (3*s+a)) - 8*C v := by
      dsimp only [P, tangent]
      simp [derivative_pow, map_ofNat] <;> ring
    rw [pd]
    simp only [φ, u, AdjoinRoot.root, map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_C,
      map_ofNat]
  have sep : P.Separable := by
    rw [separable_iff_isUnit_mk_derivative, deriv, data.2.2, show (8:AdjoinRoot P) = 2^3 by
      norm_num1]
    exact (two.pow 3).mul yunit
  obtain ⟨monic, deg⟩ := tangent_degree a b s v
  exact ⟨monic.etale_adjoinRoot_iff.mpr sep, ⟨(AdjoinRoot.powerBasisAux' monic).reindex
    (finCongr deg)⟩⟩

end DimensionGrowth.EllipticHalving
