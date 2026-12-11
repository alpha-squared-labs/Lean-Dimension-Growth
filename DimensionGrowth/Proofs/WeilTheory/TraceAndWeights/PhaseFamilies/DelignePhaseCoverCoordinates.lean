/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseFrobeniusPoints
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCharacterLine
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Frobenius on the root pairs of the additive and quadratic covers of
the original phase. The coordinate on a fixed orbit is evaluated in its
specified extension field. -/
@[expose] public noncomputable section
set_option quotPrecheck false
open scoped Classical
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "S" => ↥(A.domain (t))
local notation "P" => phaseFibrePermutation j A desc z
local notation "φ" => phaseFieldFrobenius j
local notation "r" x:arg => A.value (t) (x : S).val
local notation "u" x:arg => A.unit (t) (x : S).val

def phaseAdditiveRoot (x : S) : Fibre k (r x) :=
  ⟨_,(exists_root k (Alg k) (r x)).choose_spec⟩

def phaseSquareRoot (x : S) : {b : Alg k // b^2 = u x} :=
  ⟨_,(IsAlgClosed.exists_pow_nat_eq (u x) (by decide : 0 < 2)).choose_spec⟩

def phaseRootFrobenius (x : S) (a : Fibre k (r x)) : Fibre k (r ((P) x)) :=
  ⟨(φ) a.val,by rw [← map_pow,← map_sub,a.property,(phaseFibrePermutation_values j A desc z x).1]⟩

def phaseAdditiveTranslation (x : S) : k :=
  coordinate (phaseAdditiveRoot j A z ((P) x)) (phaseRootFrobenius j A desc z x (phaseAdditiveRoot j A z x))

def phaseSquareSign (x : S) : ℤ :=
  if (φ) (phaseSquareRoot j A z x).val = (phaseSquareRoot j A z ((P) x)).val then 1 else -1

omit [Fintype k] in
theorem phaseSquareSign_action (x : S) :
    (φ) (phaseSquareRoot j A z x).val =
    (phaseSquareSign j A desc z x : Alg k) * (phaseSquareRoot j A z ((P) x)).val := by
  have h := (sq_eq_sq_iff_eq_or_eq_neg).mp (show ((φ) (phaseSquareRoot j A z x).val)^2 =
      (phaseSquareRoot j A z ((P) x)).val^2 by
    rw [← map_pow,(phaseSquareRoot j A z x).property,(phaseSquareRoot j A z ((P) x)).property,
      (phaseFibrePermutation_values j A desc z x).2])
  unfold phaseSquareSign
  split <;> rename_i eq
  · simpa using eq
  · simpa using h.resolve_left eq

/-- In the chosen root coordinates, pullback by arithmetic Frobenius acts
on sections of the signed additive character line by this multiplier. -/
def phaseFrobeniusMultiplier (ψ : AddChar k ℂ) (x : S) : ℂ :=
  (phaseSquareSign j A desc z x : ℂ) * ψ (phaseAdditiveTranslation j A desc z x)

theorem phaseFrobeniusMultiplier_norm (ψ : AddChar k ℂ) (x : S) :
    ‖phaseFrobeniusMultiplier j A desc z ψ x‖ = 1 := by
  rw [phaseFrobeniusMultiplier,norm_mul]
  have h : ‖ψ (phaseAdditiveTranslation j A desc z x)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one
      (by rw [← ψ.map_nsmul_eq_pow, card_nsmul_eq_zero, ψ.map_zero_eq_one]) (Fintype.card_ne_zero (α := k))
  rw [h,mul_one]
  unfold phaseSquareSign
  split <;> simp

private theorem fixedAdditive (ψ : AddChar k ℂ) (x : S) (fixed : (P) x = x) (v : E) (hv : j v = r x) :
    ψ (phaseAdditiveTranslation j A desc z x) = ψ (Algebra.trace k E v) := by
  let : Algebra E (Alg k) := j.toRingHom.toAlgebra
  let : IsScalarTower k E (Alg k) := IsScalarTower.of_algebraMap_eq fun y ↦ (j.commutes y).symm
  let : Algebra.IsAlgebraic E (Alg k) := Algebra.IsAlgebraic.tower_top (K := k) E
  let a := phaseAdditiveRoot j A z x
  have root : a.val ^ Fintype.card k - a.val = algebraMap E (Alg k) v := a.property.trans hv.symm
  have trans := coordinate_spec (phaseAdditiveRoot j A z ((P) x)) (phaseRootFrobenius j A desc z x a)
  change (φ) a.val = (phaseAdditiveRoot j A z ((P) x)).val + algebraMap k (Alg k) (phaseAdditiveTranslation j A desc z x) at trans
  rw [fixed] at trans
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E (Alg k)
  have co : phaseAdditiveTranslation j A desc z x = (translation root σ).toAdd := by
    apply (algebraMap k (Alg k)).injective
    rw [translation_spec]
    exact eq_sub_of_add_eq' trans.symm
  rw [co,← geometricFrobenius_value ψ root]
  change ψ (translation root σ).toAdd = (↑((ψ.toMonoidHom.toHomUnits.comp (translation root))⁻¹ σ⁻¹) : ℂ)
  simp

theorem phaseFrobeniusMultiplier_fixed (ψ : AddChar k ℂ) (odd : ringChar E ≠ 2)
    (x : S) (fixed : (P) x = x) (v b : E) (hv : j v = r x) (hb : j b = u x) (nz : b ≠ 0) :
    phaseFrobeniusMultiplier j A desc z ψ x = (quadraticChar E b : ℂ) * ψ (Algebra.trace k E v) := by
  rw [phaseFrobeniusMultiplier,fixedAdditive j A desc z ψ x fixed v hv]
  congr 1
  have pow := (phaseSquareRoot j A z x).property.trans hb.symm
  let a := (phaseSquareRoot j A z x).val
  have ea := congrArg j (quadraticChar_eq_pow_of_char_ne_two' odd b)
  rw [map_intCast,map_pow] at ea
  have oddq := FiniteField.odd_card_of_char_ne_two odd
  have q : Fintype.card E = 2 * (Fintype.card E / 2) + 1 := by omega
  have mov : (φ) a = (quadraticChar E b : Alg k) * a := by
    rw [phaseFieldFrobenius_apply]
    conv_lhs => rw [q,pow_succ,pow_mul,pow,← ea]
  have an : a ≠ 0 := by
    intro zero
    exact ((map_ne_zero j).mpr nz) (pow.symm.trans (by change a^2 = 0; simp [zero]))
  have two : (2 : Alg k) ≠ 0 := by
    simpa only [map_ofNat] using ((map_ne_zero j).mpr (Ring.two_ne_zero odd))
  unfold phaseSquareSign
  rw [fixed]
  rcases sq_eq_one_iff.mp (quadraticChar_sq_one nz) with pos | neg
  · simp only [pos,Int.cast_one,one_mul] at mov ⊢
    rw [ite_eq_left mov,Int.cast_one]
  · simp only [neg,Int.cast_neg,Int.cast_one,neg_one_mul] at mov ⊢
    have ne : (φ) a ≠ a := by
      intro eq
      have prod : (2 : Alg k) * a = 0 := by linear_combination mov - eq
      exact an ((mul_eq_zero.mp prod).resolve_left two)
    rw [ite_eq_right ne,Int.cast_neg,Int.cast_one]

end DimensionGrowth.Deligne
