/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Field.Equiv

/-! Concrete integral lifts of all finite binary characters used on the
Katz pencil. The positive precision rings are W(S)/(2^(m+1)). -/

public noncomputable section
namespace DimensionGrowth.Katz
variable (S : Type) [Field S] [Finite S] [CharP S 2]
local notation "W" => WittVector 2 S
local notation "I" => Ideal.span ({(2:W)} : Set W)

/-- Precision m+1 in the binary Witt ring of the residue field. -/
abbrev wittCharacterLevel (m : ℕ) := (W) ⧸ (I)^(m+1)

local notation "A" m:arg => wittCharacterLevel S m

/-- Reduction modulo the indicated power retains exactly the initial Witt coordinates. -/
def wittCharacterTruncation (m : ℕ) : A m ≃+* TruncatedWittVector 2 (m+1) S := by
  have ker : (I)^(m+1) = RingHom.ker (WittVector.truncate (p := 2) (R := S) (m+1)) := by
    ext z
    rw [Ideal.span_singleton_pow,WittVector.mem_ker_truncate]
    exact WittVector.mem_span_p_pow_iff_le_coeff_eq_zero z (m+1)
  exact (Ideal.quotEquivOfEq ker).trans
    (RingHom.quotientKerEquivOfSurjective (WittVector.truncate_surjective (p := 2) (m+1) S))

theorem wittCharacterLevel_card (m : ℕ) : Nat.card (A m) = Nat.card S ^ (m+1) := by
  let := Fintype.ofFinite S
  rw [Nat.card_congr (wittCharacterTruncation S m).toEquiv,Nat.card_eq_fintype_card,
    TruncatedWittVector.card,Nat.card_eq_fintype_card]

/-- The scalar action is induced by W(𝔽₂) → W(S). -/
@[expose] def wittBinaryHom : ℤ_[2] →+* (W) :=
  (WittVector.map (ZMod.castHom (by decide : 2 ∣ 2) S)).comp (WittVector.fromPadicInt 2)

@[instance_reducible] def wittCharacterLevelScalars (m : ℕ) : Algebra ℤ_[2] (A m) :=
  ((Ideal.Quotient.mk _).comp (wittBinaryHom S)).toAlgebra

omit [Finite S] in
theorem wittBinaryHom_injective : Function.Injective (wittBinaryHom S) :=
  (WittVector.map_injective _ (ZMod.castHom (by decide : 2 ∣ 2) S).injective).comp
    (fun _ _ h ↦ (WittVector.toPadicInt_comp_fromPadicInt_ext 2 _).symm.trans
      ((congrArg (WittVector.toPadicInt 2) h).trans (WittVector.toPadicInt_comp_fromPadicInt_ext 2 _)))

omit [Finite S] [CharP S 2] in
theorem wittCharacterLevel_ann (m : ℕ) : (2 : A m)^(m+1) = 0 := by
  change (Ideal.Quotient.mk ((I)^(m+1))) (2:W) ^ (m+1) = 0
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The residue field of each actual Witt coefficient ring is the original field. -/
def wittCharacterLevelResidueEquiv (m : ℕ) :
    (A m) ⧸ Ideal.span ({(2:A m)} : Set (A m)) ≃+* S := by
  have same : (I).map (Ideal.Quotient.mk ((I)^(m+1))) = Ideal.span ({(2:A m)} : Set (A m)) := by
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  exact (Ideal.quotEquivOfEq same.symm).trans
    ((DoubleQuot.quotQuotEquivQuotOfLE (Ideal.pow_le_self (Nat.succ_ne_zero m))).trans WittVector.quotientPEquiv)

theorem wittCharacterLevel_maximal (m : ℕ) : (Ideal.span ({(2:A m)} : Set (A m))).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ ((wittCharacterLevelResidueEquiv S m).toMulEquiv.isField (Field.toIsField S))

omit [Finite S] in
/-- The Teichmüller lift of the actual character, reduced to the indicated precision. -/
def wittLevelCharacter {k : Type} [AddCommGroup k] (m : ℕ) (ψ : AddChar k S) : AddChar k (A m) :=
  (((Ideal.Quotient.mk ((I)^(m+1))).toMonoidHom).comp (WittVector.teichmuller 2)).compAddChar ψ

/-- The original coefficient reduction sends each Teichmüller character
to exactly the same lift at the lower precision. -/
def wittCharacterReduce {m n : ℕ} (le : m ≤ n) : A n →+* A m :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ le))

omit [Finite S] in
theorem wittCharacterReduce_scalars {m n : ℕ} (le : m ≤ n) :
    (wittCharacterReduce S le).comp (wittCharacterLevelScalars S n).algebraMap =
      (wittCharacterLevelScalars S m).algebraMap := by
  ext z
  rfl

omit [Finite S] [CharP S 2] in
theorem wittLevelCharacter_reduce {k : Type} [AddCommGroup k] {m n : ℕ} (le : m ≤ n) (ψ : AddChar k S) :
    (wittCharacterReduce S le).toMonoidHom.compAddChar (wittLevelCharacter S n ψ) = wittLevelCharacter S m ψ := by
  ext x
  rfl

theorem wittLevelCharacter_ne_one {k : Type} [AddCommGroup k] (m : ℕ) (ψ : AddChar k S) (nt : ψ ≠ 1) :
    wittLevelCharacter S m ψ ≠ 1 := by
  intro h
  let π := Ideal.Quotient.factor (show (I)^(m+1) ≤ (I) from Ideal.pow_le_self (Nat.succ_ne_zero m))
  apply nt
  ext x
  have e := congrArg (fun χ : AddChar k (A m) ↦ WittVector.quotientPEquiv (π (χ x))) h
  change (WittVector.teichmuller 2 (ψ x)).coeff 0 = WittVector.quotientPEquiv (π 1) at e
  simpa only [WittVector.teichmuller_coeff_zero,map_one,one_apply] using e

end DimensionGrowth.Katz
