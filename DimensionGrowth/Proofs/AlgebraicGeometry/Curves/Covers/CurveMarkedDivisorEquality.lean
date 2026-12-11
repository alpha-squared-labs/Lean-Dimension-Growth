/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedPredicates

/-! Equality of two sums of marked points is a finite disjunction over
bijections of their indexing sets. Multiplicities are ordinary natural
numbers, independently of the scalar characteristic. -/
@[expose] public noncomputable section
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.CurveMarkedPredicates
variable {X : Type} (o : X)
local notation "Y" => {x : X // x ≠ o}

theorem markedDivisor_eq_iff_equiv {a b : ℕ} (x : Fin a → Y) (y : Fin b → Y) :
    (∑ i, WeilDivisor.ofPoint (x i).val) = (∑ j, WeilDivisor.ofPoint (y j).val) ↔
      ∃ e : Fin a ≃ Fin b, ∀ i, x i = y (e i) := by
  classical
  constructor
  · intro eq
    have card (z : Y) : Fintype.card {i // x i = z} = Fintype.card {j // y j = z} := by
      have f (d : ℕ) (t : Fin d → Y) : (∑ i, WeilDivisor.ofPoint (t i).val).coeff z.val =
          (Fintype.card {i // t i = z} : ℤ) := by
        let s : CurveOrderedDivisor.Tuple o d := ⟨Fin.last d,t⟩
        have := CurveOrderedDivisor.divisor_coeff o d s z.val
        simpa only [s,CurveOrderedDivisor.divisor,Fin.val_last,Fintype.card_subtype,
          Subtype.val_inj] using this
      exact_mod_cast (f a x).symm.trans ((congrArg (fun D : WeilDivisor X ↦ D.coeff z.val) eq).trans (f b y))
    let e (z : Y) := Fintype.equivOfCardEq (card z)
    exact ⟨Equiv.ofFiberEquiv e,fun i ↦ (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨e,h⟩
    exact Fintype.sum_equiv e _ _ (fun i ↦ congrArg (fun t : Y ↦ WeilDivisor.ofPoint t.val) (h i))

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
  (point : {x : X // x ≠ o} → Vec k n)

theorem markedDivisor_equality_test (inj : Function.Injective point) {ι : Type}
    {a b : ℕ} (x : Fin a → ι) (y : Fin b → ι) : Test point (fun u ↦
    (∑ i, WeilDivisor.ofPoint (u (x i)).val) = (∑ j, WeilDivisor.ofPoint (u (y j)).val)) := by
  classical
  have t := Test.some (fun e : Fin a ≃ Fin b ↦ Test.all
    (fun i : Fin a ↦ Test.equal (point := point) inj (x i) (y (e i))))
  exact t.congr fun u ↦ (markedDivisor_eq_iff_equiv o (u ∘ x) (u ∘ y)).symm

end DimensionGrowth.CurveMarkedPredicates
