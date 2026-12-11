/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanPolynomialCover
public import Mathlib.NumberTheory.RatFunc.Ostrowski
public import TauCeti.RingTheory.Valuation.Discrete.Normalize
public import TauCeti.RingTheory.Valuation.Surjective

/-! The valuation at infinity under the finite separable map of rational
function fields given by `t = P(x)`. -/

@[expose] public noncomputable section

open Polynomial
open scoped WithZero Classical

namespace DimensionGrowth.KloostermanPolynomialCover

variable {k : Type} [Field k]

/-- The inclusion of the target function field into the source in their rational
coordinates. -/
def substitution (P : Polynomial k) (hp : P.derivative ≠ 0) : RatFunc k →ₐ[k] RatFunc k :=
  (base P).val.comp (parameterEquiv P hp).toAlgHom

@[simp] theorem substitution_X (P : Polynomial k) (hp : P.derivative ≠ 0) :
    substitution P hp RatFunc.X = value P :=
  parameterEquiv_X P hp

/-- The map used for valuations is the same inclusion as the one defining
the generic Galois restriction in the common separable closure. -/
theorem embedding_substitution (P : Polynomial k) (hp : P.derivative ≠ 0) (f : RatFunc k) :
    embedding P hp (substitution P hp f) = algebraMap (RatFunc k) (Closure k) f :=
  (embedding_base P hp (parameterEquiv P hp f)).trans
    (congrArg _ ((parameterEquiv P hp).symm_apply_apply f))

abbrev infinity (k : Type) [Field k] : Valuation (RatFunc k) ℤᵐ⁰ :=
  RatFunc.inftyValuation k

theorem infinity_surjective : Function.Surjective (infinity k) := by
  intro γ
  rcases eq_or_ne γ 0 with rfl | h
  · exact ⟨0, map_zero _⟩
  · exact ⟨RatFunc.X ^ WithZero.log γ, by rw [RatFunc.inftyValuation.X_zpow, WithZero.exp_log h]⟩

theorem infinity_apply {f : RatFunc k} (hf : f ≠ 0) :
    infinity k f = WithZero.exp f.intDegree :=
  RatFunc.inftyValuation_of_ne_zero k hf

theorem infinity_ord (f : RatFunc k) : (infinity k).ord f = -f.intDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [Valuation.ord_def]
  · rw [Valuation.ord_def, infinity_apply hf, WithZero.log_exp]

/-- Every nonconstant polynomial has a pole at infinity of exactly its degree.
For zero both sides take the additive order convention zero. -/
theorem infinity_polynomial_ord (R : Polynomial k) :
    (infinity k).ord (value R) = -(R.natDegree : ℤ) := by
  rw [infinity_ord, value, RatFunc.intDegree_polynomial]

theorem degree_pos_of_derivative (P : Polynomial k) (hp : P.derivative ≠ 0) :
    0 < P.natDegree :=
  Nat.pos_of_ne_zero fun h ↦ hp (derivative_of_natDegree_zero h)

theorem derivative_ne_zero_of_degree_cast (P : Polynomial k) (degreeUnit : (P.natDegree : k) ≠ 0) :
    P.derivative ≠ 0 := by
  have positive : 0 < P.natDegree := Nat.pos_of_ne_zero fun h ↦ degreeUnit (by simp [h])
  have pred : P.natDegree - 1 + 1 = P.natDegree := by omega
  have lead := leadingCoeff_ne_zero.mpr (show P ≠ 0 from fun h ↦ by simp [h] at positive)
  intro zero
  have vanish := congrArg (fun Q : k[X] ↦ Q.coeff (P.natDegree - 1)) zero
  simp only [coeff_derivative, ← Nat.cast_add_one, pred, coeff_natDegree, coeff_zero] at vanish
  exact mul_ne_zero lead degreeUnit vanish

abbrev infinityRestriction (P : Polynomial k) (hp : P.derivative ≠ 0) :
    Valuation (RatFunc k) ℤᵐ⁰ :=
  (infinity k).comap (substitution P hp).toRingHom

instance (P : Polynomial k) (hp : P.derivative ≠ 0) :
    (infinityRestriction P hp).IsTrivialOn k where
  eq_one c hc := by
    change infinity k (substitution P hp (algebraMap k (RatFunc k) c)) = 1
    rw [(substitution P hp).commutes]
    exact Valuation.IsTrivialOn.eq_one c hc

theorem infinityRestriction_X (P : Polynomial k) (hp : P.derivative ≠ 0) :
    infinityRestriction P hp RatFunc.X = WithZero.exp (P.natDegree : ℤ) := by
  change infinity k (substitution P hp RatFunc.X) = _
  rw [substitution_X]
  exact RatFunc.inftyValuation.polynomial k (fun h ↦ hp (by simp [h]))

theorem infinityRestriction_X_gt_one (P : Polynomial k) (hp : P.derivative ≠ 0) :
    1 < infinityRestriction P hp RatFunc.X := by
  rw [infinityRestriction_X, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  exact_mod_cast degree_pos_of_derivative P hp

/-- For every target rational function, substitution multiplies its pole and
zero orders at infinity by the degree of P. -/
theorem infinity_substitution_ord (P : Polynomial k) (hp : P.derivative ≠ 0) (f : RatFunc k) :
    (infinityRestriction P hp).ord f = (P.natDegree : ℤ) * (infinity k).ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [Valuation.ord_def]
  · rw [Valuation.ord_def, infinity_ord,
      RatFunc.valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X
        (infinityRestriction_X_gt_one P hp) hf,
      infinityRestriction_X, WithZero.log_zpow, WithZero.log_exp, zsmul_eq_mul]
    push_cast
    ring

/-- The order index of the restricted normalized valuation is the
ramification index of the map at infinity. -/
theorem infinity_ramificationIndex (P : Polynomial k) (hp : P.derivative ≠ 0) :
    (infinityRestriction P hp).ordIndex = P.natDegree := by
  rw [Valuation.ordIndex_eq_mul_of_forall_ord_eq _ _ (infinity_substitution_ord P hp),
    Valuation.ordIndex_eq_one_of_surjective _ infinity_surjective, mul_one]

theorem infinityRestriction_isEquiv (P : Polynomial k) (hp : P.derivative ≠ 0) :
    (infinityRestriction P hp).IsEquiv (infinity k) :=
  RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X (infinityRestriction_X_gt_one P hp)

/-- Among normalized discrete valuations trivial on the constants, exactly the
source infinity restricts to the target infinity. -/
theorem unique_infinity_above (P : Polynomial k) (hp : P.derivative ≠ 0)
    (u : Valuation (RatFunc k) ℤᵐ⁰) [u.IsTrivialOn k] (hu : Function.Surjective u) :
    (u.comap (substitution P hp).toRingHom).IsEquiv (infinity k) ↔ u = infinity k := by
  constructor
  · intro above
    have hx : 1 < u RatFunc.X := by
      by_contra! bounded
      have hP : u (value P) ≤ 1 := Polynomial.valuation_le_one_of_valuation_X_le_one k bounded P
      have hle := (Valuation.isEquiv_iff_val_le_one.mp above (x := RatFunc.X)).mp
        (show u (substitution P hp RatFunc.X) ≤ 1 by simpa using hP)
      simp [infinity, ← WithZero.exp_zero] at hle
    exact Valuation.eq_of_isEquiv_of_surjective hu infinity_surjective
      (RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hx)
  · rintro rfl
    exact infinityRestriction_isEquiv P hp

/-- A polynomial is regular at every finite place, so the twist has no
other poles even after extending its coefficients. -/
theorem polynomial_regular_away_infinity (u : Valuation (RatFunc k) ℤᵐ⁰)
    [u.IsTrivialOn k] (hu : ¬ u.IsEquiv (infinity k)) (R : Polynomial k) :
    u (value R) ≤ 1 :=
  Polynomial.valuation_le_one_of_valuation_X_le_one k
    (le_of_not_gt fun h ↦ hu (RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X h)) R

/-- The square-centre twist has pole order at most three, including when the
polynomial degenerates to a constant. -/
theorem squareCentre_twist_infinity [NeZero (2 : k)] (a μ δ κ m d e : k)
    (nd : δ ≠ 0) (nk : κ ≠ 0) :
    -3 ≤ (infinity k).ord (value (squareCentreKloostermanTwist a μ δ κ m d e)) := by
  rw [infinity_polynomial_ord]
  have h := (fiveTernary_klPullback_degrees a μ δ κ m d e nd nk).2.2
  omega

end DimensionGrowth.KloostermanPolynomialCover
