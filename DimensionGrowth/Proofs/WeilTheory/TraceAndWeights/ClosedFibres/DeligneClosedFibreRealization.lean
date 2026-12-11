/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneParameterFieldPresentation
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineFibreRealization

/-! The shared Weil II realization uses the operators of the original
arithmetic cover on every closed fibre. The remaining closed-fibre
comparison only identifies the signed cohomology with the shared data. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
    (ι : Coeff →+* ℂ)
local notation "Ω" => Alg k
local notation "t" => extendVec j.toRingHom z
local notation "S" => A.domain (t)
local notation "ι₀" => ι.comp (algebraMap ℚ_[2] Coeff)

structure ArithmeticFibreOperators where
  operators : PhaseDeckOperators k
  strata : ∀ i α, (operators.frobenius i).charpoly.IsRoot α → CompactWeightSource E (ι₀) i α
  translatedTrace : ∀ g : PhaseDeck k, (Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) : ℂ) =
    ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (operators.action i g ∘ₗ operators.frobenius i)

def ClosedFibrePresentation.arithmeticOperators (C : ClosedFibrePresentation j A z)
    {b : ℕ} (bound : A.bounded b) (pt : (S).Nonempty)
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p) :
    ArithmeticFibreOperators j A desc z ι := by
  let D := closedFibrePolynomialOperators j A z C.equations C.phase C.unit bound pt C.locus C.values p e card hp (ι₀)
  have spec := closedFibrePolynomialOperators_spec j A desc z C.equations C.phase C.unit bound pt C.locus C.values
    p e card hp (ι₀)
  exact ⟨D,spec.1,spec.2.2⟩

/-- Only the arithmetic presentation and compactification are chosen.
The operators themselves are the Frobenius and deck maps on the compact
cohomology of that presentation. -/
def closedArithmeticFibreOperators (odd : ringChar k ≠ 2) (size : ∃ b, A.bounded b) (pt : (S).Nonempty)
    (closed : zeroLocus Ω (vanishingIdeal Ω (S)) = (S)) : ArithmeticFibreOperators j A desc z ι := by
  let C := residueFibrePresentation A (t) desc size.choose_spec closed
  let presented := C.extendResidue j z A
  let p := ringChar E
  have card := FiniteField.card E p
  letI : Fact p.Prime := ⟨card.choose_spec.1⟩
  have hp : 2 ≠ p := by
    change 2 ≠ ringChar E
    rw [← Algebra.ringChar_eq k E]
    exact odd.symm
  exact presented.arithmeticOperators j A desc z ι size.choose_spec pt p card.choose card.choose_spec.2 hp

def ArithmeticFibreOperators.agrees (D : ArithmeticFibreOperators j A desc z ι) (H : EtaleData) (ψ : AddChar k ℂ) : Prop :=
  (∀ i, H.eigenvalues A ψ j z i = D.operators.signedSpectrum ψ i) ∧
  (∀ i, H.rank A ψ (t) i = Module.finrank ℂ (D.operators.signedSpace ψ i)) ∧
  (∀ i w, H.weightRank A ψ (t) i w =
    ((D.operators.signedSpectrum ψ i).filter (fun α ↦ ‖α‖ = residueSize E ^ ((w : ℝ)/2))).card)

def ArithmeticFibreOperators.realization (D : ArithmeticFibreOperators j A desc z ι) (H : EtaleData) (ψ : AddChar k ℂ)
    (matchData : D.agrees j A desc z ι H ψ) : PhaseDeckRealization j A desc z ι ψ H :=
  ⟨D.operators,fun i _ ↦ D.strata i,D.translatedTrace,matchData.1,matchData.2.1,matchData.2.2⟩

/-- Closed fibres only require the comparison with the three fields of
the common realization. General nonclosed fibres still require a deck model. -/
def RemainingPhaseDeckComparisons (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
    ∀ (odd : ringChar k ≠ 2) (desc : A.definedOver) (size : ∃ b, A.bounded b), ψ ≠ 1 →
    ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (j : E →ₐ[k] Alg k) (z : Vec E m) (inf : (A.domain (extendVec j.toRingHom z)).Infinite),
      ¬ UnitAffineFibre A (extendVec j.toRingHom z) →
      let S₀ := A.domain (extendVec j.toRingHom z)
      if closed : zeroLocus (Alg k) (vanishingIdeal (Alg k) S₀) = S₀ then
        (closedArithmeticFibreOperators j A desc z ι odd size inf.nonempty closed).agrees j A desc z ι H ψ
      else Nonempty (PhaseDeckRealization j A desc z ι ψ H)

theorem remainingDeckModels_of_comparisons (H : EtaleData) (h : RemainingPhaseDeckComparisons ι H) :
    RemainingPhaseDeckModels ι H := by
  intro k _ _ m n A ψ odd desc size nt E _ _ _ _ j z inf nonaff
  have x := h k m n A ψ odd desc size nt E j z inf nonaff
  dsimp only at x
  split at x
  next closed =>
    exact ⟨(closedArithmeticFibreOperators j A desc z ι odd size inf.nonempty closed).realization j A desc z ι H ψ x⟩
  next => exact x

end DimensionGrowth.Deligne
