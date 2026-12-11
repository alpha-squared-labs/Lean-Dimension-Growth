/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import Mathlib.FieldTheory.Finite.Extension

/-! The fixed matrices of the untwisted and transposed residue
Frobenius are exactly the split matrices and the Hermitian matrices
over a quadratic extension of the actual residue field. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

def determinantFieldFrobenius (k : Type) [Field k] [Fintype k] {L : Type} [Field L] {n : ℕ}
    (twist : Bool) (M : Mat L n) : Mat L n :=
  if twist then (M.map (·^Fintype.card k))ᵀ else M.map (·^Fintype.card k)

theorem determinantField_splitEntries {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L]
    {n : ℕ} (M : Mat L n) : determinantFieldFrobenius k false M=M ↔
      ∃ A : Mat k n,A.map (algebraMap k L)=M := by
  constructor
  · intro fixed
    have coordinate (i j : Fin n) : M i j∈Set.range (algebraMap k L) :=
      (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp (congrFun (congrFun fixed i) j)
    choose A entries using coordinate
    exact ⟨A,Matrix.ext entries⟩
  · rintro ⟨A,rfl⟩
    exact Matrix.ext fun i j ↦ (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mpr ⟨A i j,rfl⟩

theorem determinantField_hermitianEntries {k E L : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    [Field L] [Algebra E L] (card : Fintype.card E=Fintype.card k^2) (M : Mat L 3) :
    determinantFieldFrobenius k true M=M ↔
      ∃ A : Mat E 3,frobeniusAdj (k:=k) A=A ∧ A.map (algebraMap E L)=M := by
  let q := Fintype.card k
  constructor
  · intro fixed
    have h (i j : Fin 3) : (M j i)^q=M i j := congrFun (congrFun fixed i) j
    have coordinate (i j : Fin 3) : M i j∈Set.range (algebraMap E L) := by
      apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp
      rw [card,show Fintype.card k^2=q*q from pow_two q,pow_mul,h j i,h i j]
    choose A entries using coordinate
    refine ⟨A,Matrix.ext (fun i j ↦ (algebraMap E L).injective ?_),Matrix.ext entries⟩
    change algebraMap E L ((A j i)^q)=algebraMap E L (A i j)
    rw [map_pow,entries,entries,h]
  · rintro ⟨A,fixed,rfl⟩
    ext i j
    change (algebraMap E L (A j i))^q=algebraMap E L (A i j)
    rw [←map_pow]
    exact congrArg (algebraMap E L) (congrFun (congrFun fixed i) j)

/-- One ground or quadratic field works simultaneously for all the fixed
matrices, including the geometric trace normal. -/
theorem determinantField_fixedCoordinates (k : Type) [Field k] [Fintype k] (twist : Bool) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra k E) (φ : E →ₐ[k] Alg k),
      finrank k E=(if twist then 2 else 1) ∧ ∀ M : Mat (Alg k) 3, determinantFieldFrobenius k twist M=M ↔
        ∃ A : Mat E 3,(finrank k E=2 → frobeniusAdj (k:=k) A=A) ∧ A.map φ=M := by
  cases twist with
  | false =>
    let φ := Algebra.ofId k (Alg k)
    refine ⟨k,inferInstance,inferInstance,inferInstance,φ,by simp,fun M ↦ ?_⟩
    rw [determinantField_splitEntries]
    constructor
    · rintro ⟨A,hA⟩
      exact ⟨A,by simp,hA⟩
    · rintro ⟨A,_,hA⟩
      exact ⟨A,hA⟩
  | true =>
    let p := ringChar k
    let : Fact p.Prime := ⟨(FiniteField.card k p).choose_spec.1⟩
    let E := FiniteField.Extension k p 2
    let : Fintype E := Fintype.ofFinite _
    let φ : E →ₐ[k] Alg k := IsAlgClosed.lift
    let : Algebra E (Alg k) := φ.toRingHom.toAlgebra
    have d : finrank k E=2 := FiniteField.finrank_extension k p 2
    have size : Fintype.card E=Fintype.card k^2 := (Fintype.card_eq_nat_card).trans
      ((FiniteField.natCard_extension k p 2).trans (congrArg (·^2) (Nat.card_eq_fintype_card)))
    refine ⟨E,inferInstance,inferInstance,inferInstance,φ,d,fun M ↦ ?_⟩
    rw [determinantField_hermitianEntries (E:=E) size,d]
    simp only [forall_const]
    rfl

end DimensionGrowth
