/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckFrobenius

/-! On the common geometric affine cover the Frobenius of the arithmetic
twist is Frobenius followed by subtraction of the additive deck parameter
and multiplication by the quadratic sign. -/

@[expose] public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open DeckPair
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
  (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
  {R : Type} [CommRing R] [Algebra E R] (r s : R)
local notation "Ω" => Alg k
variable [Algebra E (Alg k)] (hj : ∀ u : E, algebraMap E (Alg k) u = j u)
local notation "r₁" => r - algebraMap E R D.offset
local notation "s₁" => algebraMap E R D.scale⁻¹*s
local notation "V" => geometricRing (k := k) (E := E) Ω r s
local notation "W" => geometricRing (k := k) (E := E) Ω r₁ s₁
local notation "δ" => algebraMap k Ω g.1
local notation "ε" => (if g.2 then (-1 : Ω) else 1)
local notation "Q" => Fintype.card E
local notation "a" => D.additive
local notation "b" => D.square
local notation "X₁" => x (k := k) (E := E) Ω r₁ s₁
local notation "Y₁" => y (k := k) (E := E) Ω r₁ s₁
local notation "h" => algebraMap Ω W

/-- A coordinate identification directly between the two arithmetic
algebras tensored over the field of definition. -/
def arithmeticTwistComparison : V ≃ₐ[Ω] W :=
  translateEquiv Ω r₁ s₁ r s a (Units.mk0 b D.nonzero) D.offset (Units.mk0 D.scale (D.scale_ne j g))
    ((sub_add_cancel ..).symm) (by dsimp; rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (D.scale_ne j g),map_one,one_mul])
    ((hj D.offset).trans D.offset_eq) ((hj D.scale).trans D.scale_eq)

local notation "e₀" => arithmeticTwistComparison j g D r s hj

/-- Inverse deck translation, with the convention that its Frobenius-fixed
points have displacement g. -/
def inverseDeckTranslation : V →ₐ[Ω] V :=
  translate Ω r s r s (-δ) ε 0 1 (by simp) (by simp) (by
    rw [show (-δ)^Fintype.card k = -δ from
      ((FiniteField.frobeniusAlgHom k Ω).map_neg δ).trans (congrArg Neg.neg ((FiniteField.frobeniusAlgHom k Ω).commutes g.1))]
    simp) (by split <;> simp)

private theorem compare_chart (z : R) :
    (e₀) (chart (k := k) (E := E) Ω r s z) = chart (k := k) (E := E) Ω r₁ s₁ z := by
  simp only [arithmeticTwistComparison,translateEquiv_apply,translate_chart]
private theorem compare_x :
    (e₀) (x (k := k) (E := E) Ω r s) = X₁ + h a := by
  simp only [arithmeticTwistComparison,translateEquiv_apply,translate_x,Units.val_mk0]
private theorem compare_y :
    (e₀) (y (k := k) (E := E) Ω r s) = h b * Y₁ := by
  simp only [arithmeticTwistComparison,translateEquiv_apply,translate_y,Units.val_mk0]

local notation "F₀" => relativeFrobenius (k := k) (E := E) Ω r s
local notation "F₁" => relativeFrobenius (k := k) (E := E) Ω r₁ s₁
local notation "d₀" => inverseDeckTranslation (E := E) g r s

/-- Conjugacy on the entire scalar-extended coordinate ring, before taking
points or passing to a reduced scheme. -/
theorem arithmeticTwistComparison_frobenius :
    (F₁).comp (e₀).toAlgHom = (e₀).toAlgHom.comp ((F₀).comp (d₀)) := by
  apply geometric_ext
  · intro z
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,compare_chart,inverseDeckTranslation,translate_chart]
    rw [show F₁ (chart (k := k) (E := E) Ω r₁ s₁ z) = _ from relativeFrobenius_right ..,
      show F₀ (chart (k := k) (E := E) Ω r s z) = _ from relativeFrobenius_right ..,map_pow]
    exact congrArg (· ^ Q) (compare_chart j g D r s hj z).symm
  · simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,compare_x,inverseDeckTranslation,translate_x,
      map_add,AlgHom.commutes]
    rw [relativeFrobenius_right,relativeFrobenius_right,map_pow,compare_x,
      show (X₁ + h a)^Q = X₁^Q + (h a)^Q from (FiniteField.frobeniusAlgHom E W).map_add ..,
      ← map_pow (h) a,show a^Q = a+δ from D.additiveMove,map_add,map_neg]
    abel
  · simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,compare_y,inverseDeckTranslation,translate_y,
      map_mul,AlgHom.commutes]
    rw [relativeFrobenius_right,relativeFrobenius_right,map_pow,compare_y,mul_pow,← map_pow (h) b,
      show b^Q = ε*b from D.squareMove,map_mul (h) ε b]
    split <;> simp

end DimensionGrowth.Deligne
