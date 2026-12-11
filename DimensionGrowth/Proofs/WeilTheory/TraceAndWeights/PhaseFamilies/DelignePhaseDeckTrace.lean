/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseDeckFixed
import Mathlib.Data.Fintype.Prod

/-! The arithmetic side of the equivariant trace formula on every bounded
geometric phase fibre. Translated fixed lifts recover precisely the original
quadratic and additive weights at the specified extension field. -/
@[expose] public noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace DimensionGrowth.Deligne
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "rat" => {y : Vec E n // extendVec j.toRingHom y ∈ A.domain (t)}

def phaseDeckCharacter (ψ : AddChar k ℂ) (g : k × Bool) : ℂ := (if g.2 then -1 else 1) * ψ g.1

theorem phaseDeckCharacter_index (ψ : AddChar k ℂ) (y : rat) :
    phaseDeckCharacter ψ (phaseDeckIndex j A desc z y) =
      phaseFrobeniusMultiplier j A desc z ψ ((phaseFibreFixedEquiv j A desc z).symm y).val := by
  let x := ((phaseFibreFixedEquiv j A desc z).symm y).val
  have h := ((phaseFibreFixedEquiv j A desc z).symm y).property
  change _ = phaseFrobeniusMultiplier j A desc z ψ x
  simp only [phaseFrobeniusMultiplier,phaseDeckCharacter,phaseDeckIndex,phaseSquareSign]
  change (if decide (_ ≠ _) then _ else _) * _ = ((if _ then _ else _ : ℤ) : ℂ) * _
  change _ = ((if phaseFieldFrobenius j (phaseSquareRoot j A z x).val =
    (phaseSquareRoot j A z (phaseFibrePermutation j A desc z x)).val then 1 else -1 : ℤ) : ℂ) * _
  rw [show phaseFibrePermutation j A desc z x = x from h]
  split <;> simp_all [x]

private theorem sumByFibres {I G : Type*} [Fintype I] [Fintype G] (tag : I → G) (χ : G → ℂ) :
    ∑ g, χ g * Nat.card {y : I // tag y = g} = ∑ y, χ (tag y) := by
  let f := Equiv.sigmaFiberEquiv tag
  rw [← f.sum_comp (fun y ↦ χ (tag y)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro g _
  change _ = ∑ y : {i : I // tag i = g}, χ (tag y.val)
  rw [Nat.card_eq_fintype_card]
  simp only [fun y : {i : I // tag i = g} ↦ y.property, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

/-- The (unnormalized) projector on the translated fixed points equals
2·#k times the original phase sum, even on an infinite geometric fibre. -/
theorem phaseDeckFixed_trace (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) {b : ℕ} (size : A.bounded b) :
    ∑ g : k × Bool, phaseDeckCharacter ψ g * (Nat.card (phaseTranslatedLifts j A desc z g) : ℂ) =
      ((Fintype.card k : ℂ)*2) * extensionSum A j ψ z := by
  have two : (2 : Alg k) ≠ 0 := Ring.two_ne_zero (by rwa [← Algebra.ringChar_eq k (Alg k)])
  let tag := phaseDeckIndex j A desc z
  have card (g : k × Bool) :
      Nat.card (phaseTranslatedLifts j A desc z g) = Nat.card {y : rat // tag y = g} * (Fintype.card k * 2) := by
    rw [Nat.card_congr (phaseTranslatedLiftsEquiv j A desc z two size g),Nat.card_prod,Nat.card_prod]
    simp only [Nat.card_eq_fintype_card,Fintype.card_bool,tag]
  simp_rw [card,Nat.cast_mul,Nat.cast_ofNat]
  rw [extensionSum_eq_fixedMultipliers j A desc z ψ odd size]
  simp_rw [← phaseDeckCharacter_index j A desc z ψ]
  change (∑ g, phaseDeckCharacter ψ g * (_ * _)) = _ * ∑ y, phaseDeckCharacter ψ (tag y)
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  calc
    _ = (∑ y, phaseDeckCharacter ψ (tag y)) * Fintype.card k * 2 :=
      congrArg (fun s : ℂ ↦ s * Fintype.card k * 2) (sumByFibres tag (phaseDeckCharacter ψ))
    _ = _ := by ring

end DimensionGrowth.Deligne
