/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryTwists
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePolynomialTrace

/-! Character projection of translated point counts commutes with excision
of one closed complement. -/
@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k]

def projectedTwistCount (ψ : AddChar k ℂ) (counts : PhaseDeck k → ℂ) :=
  (∑ g, arithmeticDeckCharacter ψ g * counts g) / ((Fintype.card k : ℂ)*2)

theorem projectedTwistCount_sub (ψ : AddChar k ℂ) (X Z : PhaseDeck k → ℂ) :
    projectedTwistCount ψ (fun g ↦ X g-Z g) = projectedTwistCount ψ X - projectedTwistCount ψ Z := by
  simp only [projectedTwistCount,mul_sub,Finset.sum_sub_distrib,sub_div]

theorem phaseDeck_projectedTrace (ψ : AddChar k ℂ) (D : PhaseDeckOperators k) (N : ℕ) :
    projectedTwistCount ψ (fun g ↦ ∑ i ∈ Finset.range N, (-1:ℂ)^i * LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i)) =
      ∑ i ∈ Finset.range N, (-1:ℂ)^i * (D.signedSpectrum ψ i).sum := by
  have card : Fintype.card (PhaseDeck k) = Fintype.card k*2 := by
    rw [Fintype.card_congr (phaseDeckCoordinates k),Fintype.card_prod,Fintype.card_bool]
  have row (i : ℕ) : (∑ g : PhaseDeck k, arithmeticDeckCharacter ψ g *
      ((-1:ℂ)^i * LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i))) =
      ((Fintype.card k:ℂ)*2) * ((-1:ℂ)^i * (D.signedSpectrum ψ i).sum) := by
    simp_rw [mul_left_comm (arithmeticDeckCharacter ψ _) ((-1:ℂ)^i)]
    rw [← Finset.mul_sum,characterFrobenius_trace (D.action i) (arithmeticDeckCharacter ψ) (D.frobenius i) (D.commute i),
      card,Nat.cast_mul,Nat.cast_ofNat]
    rw [PhaseDeckOperators.signedSpectrum,← Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    ring
  unfold projectedTwistCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [row]
  rw [← Finset.mul_sum,mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by norm_num))]

variable {E F : Type} [Field E] [Fintype E] [Field F] [Algebra k E] [Algebra F E] {m n : ℕ}
    (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "rat" => {x : Vec E n // extendVec j.toRingHom x ∈ A.domain (t)}

def polynomialProjectedCount (I : Ideal (Poly F n)) (P Q : Poly F n) (ψ : AddChar k ℂ) :=
  projectedTwistCount ψ fun g ↦
    let D := deckTwistCoordinates j (phaseDeckCoordinates k g)
    (Nat.card (polynomialChartTwistPoints I P Q (Fintype.card k) D.offset D.scale) : ℂ)

include desc in
theorem extensionSum_eq_projectedBoundaryDifference (I J : Ideal (Poly F n)) (inc : I ≤ J) (P Q : Poly F n)
    (cut : ∀ x : Vec E n, ((∀ f ∈ I, aeval x f = 0) ∧ ¬ ∀ f ∈ J, aeval x f = 0) ↔
      extendVec j.toRingHom x ∈ A.domain (t))
    (unit : ∀ x : rat, aeval x.val Q ≠ 0)
    (values : ∀ x : rat, j (aeval x.val P) = A.value (t) (extendVec j.toRingHom x.val) ∧
      j (aeval x.val Q) = A.unit (t) (extendVec j.toRingHom x.val))
    (odd : ringChar k ≠ 2) {b : ℕ} (bound : A.bounded b) (ψ : AddChar k ℂ) :
    extensionSum A j ψ z = polynomialProjectedCount j I P Q ψ - polynomialProjectedCount j J P Q ψ := by
  have total := phaseDeckFixed_trace j A desc z ψ odd bound
  rw [← (phaseDeckCoordinates k).sum_comp] at total
  simp_rw [← arithmeticDeckCharacter_apply] at total
  unfold polynomialProjectedCount
  rw [← projectedTwistCount_sub]
  have split (g : PhaseDeck k) :
      let D := deckTwistCoordinates j (phaseDeckCoordinates k g)
      (Nat.card (polynomialChartTwistPoints I P Q (Fintype.card k) D.offset D.scale) : ℂ) -
        Nat.card (polynomialChartTwistPoints J P Q (Fintype.card k) D.offset D.scale) =
        Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) := by
    let h := boundaryTwistPointsEquiv j A desc z I J inc P Q cut unit values (phaseDeckCoordinates k g)
      (deckTwistCoordinates j (phaseDeckCoordinates k g))
    have : Finite (polynomialChartTwistPoints J P Q (Fintype.card k) (deckTwistCoordinates j (phaseDeckCoordinates k g)).offset
        (deckTwistCoordinates j (phaseDeckCoordinates k g)).scale) := by unfold polynomialChartTwistPoints; infer_instance
    have : Finite (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) :=
      Finite.of_equiv _ (phaseTranslatedLiftsEquiv j A desc z
        (Ring.two_ne_zero (by rwa [← Algebra.ringChar_eq k (Alg k)])) bound (phaseDeckCoordinates k g)).symm
    have := Nat.card_congr h
    rw [Nat.card_sum] at this
    dsimp only
    rw [this,Nat.cast_add,add_sub_cancel_right]
  simp_rw [split]
  unfold projectedTwistCount
  rw [total,mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by norm_num))]

end DimensionGrowth.Deligne
