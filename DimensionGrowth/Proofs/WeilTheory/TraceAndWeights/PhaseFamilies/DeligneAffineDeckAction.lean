/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneTwistSchemeFrobenius
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticPhaseDeck

/-! The inverse translations appearing in all the arithmetic twist
comparisons act on one geometric cover and commute with its Frobenius. -/
@[expose] public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open DeckPair
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E]
  {R : Type} [CommRing R] [Algebra E R] (r s : R) [Algebra E (Alg k)]
local notation "Ω" => Alg k
local notation "V" => geometricRing (k := k) (E := E) Ω r s
local notation "h" => algebraMap Ω V
local notation "c" => chart (k := k) (E := E) Ω r s
local notation "x₀" => x (k := k) (E := E) Ω r s
local notation "y₀" => y (k := k) (E := E) Ω r s
local notation "F" => relativeFrobenius (k := k) (E := E) Ω r s
local notation "d" t:arg => inverseDeckTranslation (E := E) (phaseDeckCoordinates k t) r s

private def sign : Multiplicative (Fin 2) →* Ω where
  toFun t := if finTwoEquiv t.toAdd then -1 else 1
  map_one' := rfl
  map_mul' a b := by
    change (if finTwoEquiv (a.toAdd+b.toAdd) then _ else _) = _
    generalize a.toAdd = x
    generalize b.toAdd = y
    fin_cases x <;> fin_cases y <;> norm_num [finTwoEquiv]

private theorem onBase (t : PhaseDeck k) (z : R) : (d t) (c z) = c z := by
  simp only [inverseDeckTranslation,translate_chart]
private theorem onAdditive (t : PhaseDeck k) :
    (d t) x₀ = x₀ - h (algebraMap k Ω t.1.toAdd) := by
  simp only [inverseDeckTranslation,translate_x,map_neg,sub_eq_add_neg]
  rfl
private theorem onSquare (t : PhaseDeck k) : (d t) y₀ = h (sign (k := k) t.2) * y₀ := by
  simp only [inverseDeckTranslation,translate_y]
  rfl

/-- A single action of the additive translations and both square-root signs
on the scalar extension of the original coordinate algebra. -/
def affineDeckAction : PhaseDeck k →* (V →ₐ[Ω] V) where
  toFun t := d t
  map_one' := by
    apply geometric_ext
    · exact onBase r s 1
    · rw [onAdditive]
      change x₀ - h (algebraMap k Ω 0) = x₀
      simp
    · rw [onSquare]
      change h (sign (k := k) 1) * y₀ = y₀
      simp
  map_mul' t u := by
    apply geometric_ext
    · intro z
      change _ = (d t) ((d u) (c z))
      rw [onBase,onBase,onBase]
    · change _ = (d t) ((d u) x₀)
      rw [onAdditive,onAdditive,map_sub,onAdditive,AlgHom.commutes]
      change x₀ - h (algebraMap k Ω (t.1.toAdd+u.1.toAdd)) = _
      rw [map_add,map_add]
      abel
    · change _ = (d t) ((d u) y₀)
      rw [onSquare,onSquare,map_mul,AlgHom.commutes,onSquare]
      change h (sign (k := k) (t.2*u.2)) * y₀ = _
      rw [map_mul,map_mul]
      ring

variable [Fintype E] [Algebra k E]

/-- Each deck operator commutes with the base change of the arithmetic
Frobenius, including above the ramification locus of the square equation. -/
theorem affineDeckAction_commutes (j : E →ₐ[k] Ω) (t : PhaseDeck k) :
    (F).comp (affineDeckAction (E := E) r s t) = (affineDeckAction (E := E) r s t).comp (F) := by
  change (F).comp (d t) = (d t).comp (F)
  let Q := Fintype.card E
  have fixed (z : k) : (algebraMap k Ω z)^Q = algebraMap k Ω z :=
    (phaseFieldFrobenius_fixed_iff j _).mpr ⟨algebraMap k E z,j.commutes z⟩
  have fixSign : (sign (k := k) t.2)^Q = sign (k := k) t.2 := by
    change (if finTwoEquiv t.2.toAdd then (-1 : Ω) else 1)^Q = _
    change (if finTwoEquiv t.2.toAdd then (-1 : Ω) else 1)^Q = (if finTwoEquiv t.2.toAdd then -1 else 1)
    split
    · simpa using fixed (-1)
    · simp
  apply geometric_ext
  · intro z
    simp only [AlgHom.comp_apply,onBase]
    have powc : (F) (c z) = (c z)^Q := relativeFrobenius_right ..
    rw [powc,map_pow,onBase]
  · simp only [AlgHom.comp_apply,onAdditive,map_sub,AlgHom.commutes]
    have p : (F) x₀ = x₀^Q := relativeFrobenius_right ..
    rw [p,map_pow,onAdditive,show (x₀-h (algebraMap k Ω t.1.toAdd))^Q = x₀^Q-(h (algebraMap k Ω t.1.toAdd))^Q
      from (FiniteField.frobeniusAlgHom E V).map_sub ..,← map_pow (h),fixed]
  · simp only [AlgHom.comp_apply,onSquare,map_mul,AlgHom.commutes]
    have p : (F) y₀ = y₀^Q := relativeFrobenius_right ..
    rw [p,map_pow,onSquare,mul_pow,← map_pow (h),fixSign]

end DimensionGrowth.Deligne
