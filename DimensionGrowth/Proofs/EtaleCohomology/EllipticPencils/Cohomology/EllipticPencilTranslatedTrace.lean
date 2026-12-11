/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilFiniteTraceCriterion
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.FiniteGroupRingTrace
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.ZMod.LocalRing

/-! Ordinary traces of translated geometric Frobenius on the pencil's actual
finite cohomology. The inverse deck translation extracts the coefficient at
the original parameter. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients WeierstrassCurve

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
set_option quotPrecheck false
local notation "R" n:arg => ZMod (2^n)
local notation "S" n:arg => Level k n
local notation "V" n:arg => arithmeticFirstLevelModule m d e n

local instance scalarModule (n : ℕ) : Module (R n) (V n) :=
  Module.compHom (V n) (algebraMap (R n) (S n))
local instance scalarTower (n : ℕ) : IsScalarTower (R n) (S n) (V n) :=
  IsScalarTower.of_compHom _ _ _
attribute [local instance] levelFinite levelProjective

/-- The action on the underlying scalar module sends x to [-a] times the
actual geometric Frobenius of x. -/
def arithmeticFirstTranslatedAction (n : ℕ) (a : k) : Module.End (R n) (V n) :=
  (universal k (R n) (-a) • arithmeticFirstLevelAction m d e n).restrictScalars (R n)

theorem arithmeticFirstLevel_scalarFree (n : ℕ) : Module.Free (R n) (V n) := by
  cases n with
  | zero =>
    have : Subsingleton (R 0) := inferInstanceAs (Subsingleton (ZMod 1))
    exact Module.Free.of_subsingleton' ..
  | succ n =>
    have : Module.Finite (R (n+1)) (V (n+1)) := Module.Finite.trans (S (n+1)) _
    have := Module.Projective.trans (R (n+1)) (S (n+1)) (V (n+1))
    exact Module.free_of_flat_of_isLocalRing

/-- The formula holds even at precision zero and over non-prime residue fields. -/
theorem arithmeticFirstTranslatedTrace (n : ℕ) (a : k) :
    LinearMap.trace (R n) (V n) (arithmeticFirstTranslatedAction m d e n a) =
      (Fintype.card k : R n) * (arithmeticFirstLevelTrace m d e n).coeff (.ofAdd a) := by
  have : Module.Finite (R n) (V n) := Module.Finite.trans (S n) _
  have := arithmeticFirstLevel_scalarFree m d e n
  rw [← FiniteProjectiveTrace.value_of_free]
  have translation : universal k (R n) (-a) =
      MonoidAlgebra.single (Multiplicative.ofAdd a)⁻¹ (1 : R n) := rfl
  simpa only [Fintype.card_multiplicative, arithmeticFirstTranslatedAction, translation, arithmeticFirstLevelTrace]
    using FiniteProjectiveTrace.translated_restrictScalars (arithmeticFirstLevelAction m d e n)
      (Multiplicative.ofAdd a)

omit [NeZero (3:k)] in
private theorem residueCard_odd : Odd (Fintype.card k) := by
  apply Nat.odd_iff.mpr
  apply FiniteField.odd_card_of_char_ne_two
  intro h
  have : CharP k 2 := ringChar.of_eq h
  exact NeZero.ne (2:k) (CharP.cast_eq_zero k 2)

/-- At precision one the ordinary trace is the coefficient itself. -/
theorem arithmeticFirstTranslatedTrace_modTwo (a : k) :
    LinearMap.trace (R 1) (V 1) (arithmeticFirstTranslatedAction m d e 1 a) =
      (arithmeticFirstLevelTrace m d e 1).coeff (.ofAdd a) := by
  rw [arithmeticFirstTranslatedTrace, show (Fintype.card k : R 1) = 1 from
    (residueCard_odd (k := k)).natCast_zmod_two, one_mul]

/-- The ordinary translated trace plus the group order times the fibre trace. -/
def translatedTraceDiscrepancy (n : ℕ) (a : k) : R n :=
  LinearMap.trace (R n) (V n) (arithmeticFirstTranslatedAction m d e n a) +
    (Fintype.card k : R n) * (if (fixedSquareDoubleCover m d e a).curve.IsElliptic then
      ((fixedSquareDoubleCover m d e a).curve.frobeniusTrace : R n) else 0)

theorem translatedTraceDiscrepancy_eq (n : ℕ) (a : k) :
    translatedTraceDiscrepancy m d e n a =
      (Fintype.card k : R n) * (finiteTraceDiscrepancy m d e n).coeff (.ofAdd a) := by
  rw [translatedTraceDiscrepancy, arithmeticFirstTranslatedTrace, finiteTraceDiscrepancy_coeff,
    mul_add, add_comm]

/-- Testing constancy of the ordinary translated traces with their local
point corrections at all precisions detects exactly the nontrivial characters. -/
theorem nontrivialTrace_iff_translatedTraces (ι : Coeff →+* ℂ) :
    (∀ ψ : AddChar k ℂ, ψ ≠ 1 →
      letI := Fintype.ofFinite (fieldPoints m d e k)
      (∑ x : fieldPoints m d e k, rationalDeckTrace m d e ι ψ x) =
        -ι (LinearMap.trace Coeff _ (arithmeticCompactFrobenius m d e ι ψ 1))) ↔
      ∀ (n : ℕ) (a : k), translatedTraceDiscrepancy m d e n a =
        translatedTraceDiscrepancy m d e n 0 := by
  rw [nontrivialTrace_iff_finiteCoefficients]
  simp_rw [translatedTraceDiscrepancy_eq]
  have unit (n : ℕ) : IsUnit (Fintype.card k : R n) :=
    (ZMod.isUnit_iff_coprime ..).mpr ((Nat.coprime_two_right.mpr (residueCard_odd (k := k))).pow_right n)
  exact ⟨fun h n a ↦ congrArg (_ * ·) (h n a), fun h n a ↦ (unit n).mul_left_cancel (h n a)⟩

end DimensionGrowth.FixedSquareEllipticOpen
