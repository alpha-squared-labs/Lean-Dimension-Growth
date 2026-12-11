/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTeichmullerLift
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkSplittingProduct
import Mathlib.Tactic

/-! Fourier orthogonality in characteristic zero for the Teichmüller
points of the finite-field torus, as used in the proof of (2.9). -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {F J : Type} [Field F] [Fintype F] [Fintype J] (p : ℕ) [Fact p.Prime] [CharP F p]
variable (j : F →+* dworkResidue p)

def dworkLiftValue : F →*₀ PadicComplex p :=
  (dworkIntegers p).toSubring.subtype.toMonoidWithZeroHom.comp (dworkTeichHom p j)

theorem dworkLiftValue_injective : Function.Injective (dworkLiftValue p j) := by
  intro x y eqn
  have h : dworkTeichLift p j x=dworkTeichLift p j y := Subtype.ext eqn
  apply j.injective
  simpa only [dworkTeichLift_reduction] using congrArg (IsLocalRing.residue _) h

theorem dworkLiftValue_norm (x : F) : ‖dworkLiftValue p j x‖≤1 := (dworkTeichLift p j x).property

theorem dworkLiftValue_sum_powers (n : ℕ) :
    ∑ x : Fˣ,dworkLiftValue p j (x:F)^n=if Fintype.card F-1∣n then ((Fintype.card F-1:ℕ):PadicComplex p) else 0 := by
  classical
  let h := dworkLiftValue p j
  let φ : Fˣ →* PadicComplex p := { toFun x := h x^n, map_one' := by simp, map_mul' := by simp [mul_pow] }
  have trivial : φ=1 ↔ Fintype.card F-1∣n := by
    rw [←FiniteField.forall_pow_eq_one_iff]
    constructor
    · intro e x
      apply Units.ext
      apply dworkLiftValue_injective p j
      change h ((x:F)^n)=h 1
      rw [map_pow,map_one]
      exact DFunLike.congr_fun e x
    · intro all
      ext x
      change h x^n=1
      rw [←map_pow,←Units.val_pow_eq_pow_val,all x,Units.val_one,map_one]
  change ∑ x,φ x=_
  rw [sum_hom_units,if_congr trivial rfl rfl,Fintype.card_units]
  split_ifs <;> simp

def dworkTorusPower (x : J → Fˣ) (w : J →₀ ℕ) := ∏ i,dworkLiftValue p j (x i:F)^w i

theorem dworkTorusPower_sum (w : J →₀ ℕ) :
    ∑ x : J → Fˣ,dworkTorusPower p j x w=
      if ∀ i,Fintype.card F-1∣w i then ((Fintype.card F-1:ℕ):PadicComplex p)^Fintype.card J else 0 := by
  classical
  have grid : Fintype.piFinset (fun _ : J ↦ (univ : Finset Fˣ))=univ := by ext; simp
  unfold dworkTorusPower
  have dist := prod_univ_sum (fun _ : J ↦ (univ : Finset Fˣ))
    (fun (i : J) (x : Fˣ) ↦ dworkLiftValue p j (x:F)^w i)
  rw [grid] at dist
  rw [←dist]
  simp only [dworkLiftValue_sum_powers]
  split_ifs with all
  · simp [all]
  · push Not at all
    obtain ⟨i,hi⟩ := all
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

end DimensionGrowth.BettiPhaseGraph
