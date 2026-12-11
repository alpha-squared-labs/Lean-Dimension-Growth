/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckCharacterProjector
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactWeightSources
import Mathlib.Data.Fintype.Prod
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-! The signed-character summand on the actual additive and quadratic deck
group. Its trace follows from the translated Lefschetz identities, and its
roots inherit the integer weights of the ambient arithmetic strata. -/
public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
abbrev PhaseDeck (k : Type) [Field k] := Multiplicative k × Multiplicative (Fin 2)

@[expose] def phaseDeckCoordinates (k : Type) [Field k] : PhaseDeck k ≃ k × Bool :=
  Multiplicative.toAdd.prodCongr (Multiplicative.toAdd.trans finTwoEquiv)

private def signOfFin : Multiplicative (Fin 2) →* ℂ where
  toFun g := if finTwoEquiv g.toAdd then -1 else 1
  map_one' := by change (if finTwoEquiv 0 then (-1 : ℂ) else 1) = 1; rfl
  map_mul' a b := by
    change (if finTwoEquiv (a.toAdd + b.toAdd) then _ else _) = _
    generalize a.toAdd = x
    generalize b.toAdd = y
    fin_cases x <;> fin_cases y <;> norm_num [finTwoEquiv]

def arithmeticDeckCharacter (ψ : AddChar k ℂ) : PhaseDeck k →* ℂ :=
  (signOfFin.comp (MonoidHom.snd ..)) * (ψ.toMonoidHom.comp (MonoidHom.fst ..))

omit [Fintype k] in
theorem arithmeticDeckCharacter_apply (ψ : AddChar k ℂ) (g : PhaseDeck k) :
    arithmeticDeckCharacter ψ g = phaseDeckCharacter ψ (phaseDeckCoordinates k g) := by
  simp only [arithmeticDeckCharacter,MonoidHom.mul_apply,MonoidHom.comp_apply,AddChar.toMonoidHom_apply]
  rfl

/-- The ambient finite-dimensional graded cohomology, with commuting
Frobenius and deck operators. -/
structure PhaseDeckOperators (k : Type) [Field k] where
  dimension : ℕ → ℕ
  frobenius : ∀ i, End ℂ (Fin (dimension i) → ℂ)
  action : ∀ i, Representation ℂ (PhaseDeck k) (Fin (dimension i) → ℂ)
  commute : ∀ i g, frobenius i ∘ₗ action i g = action i g ∘ₗ frobenius i

namespace PhaseDeckOperators
variable (D : PhaseDeckOperators k) (ψ : AddChar k ℂ)

abbrev signedSpace (i : ℕ) := (characterTwist (D.action i) (arithmeticDeckCharacter ψ)).invariants

abbrev signedFrobenius (i : ℕ) : End ℂ (D.signedSpace ψ i) :=
  characterFrobenius (D.action i) _ (D.frobenius i) (D.commute i)

@[expose] def signedSpectrum (i : ℕ) := (D.signedFrobenius ψ i).charpoly.roots

omit [Fintype k] in
theorem signedSpectrum_card (i : ℕ) : (D.signedSpectrum ψ i).card = finrank ℂ (D.signedSpace ψ i) := by
  rw [signedSpectrum,IsAlgClosed.card_roots_eq_natDegree,LinearMap.charpoly_natDegree]

omit [Fintype k] in
/-- Every root in the character summand occurs on the ambient space. -/
theorem signedSpectrum_root (i : ℕ) (α : ℂ) (h : α ∈ D.signedSpectrum ψ i) :
    (D.frobenius i).charpoly.IsRoot α := by
  have hu := invariantCharacter_stable (D.action i) (arithmeticDeckCharacter ψ) (D.frobenius i) (D.commute i)
  have div : (D.signedFrobenius ψ i).charpoly ∣ (D.frobenius i).charpoly := by
    rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (D.signedSpace ψ i) (D.frobenius i) hu]
    exact dvd_mul_right _ _
  exact (Polynomial.isRoot_of_mem_roots h).dvd div

theorem signedSpectrum_trace (odd : ringChar k ≠ 2) {b : ℕ} (size : A.bounded b)
    (fixed : ∀ g : PhaseDeck k, (Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) : ℂ) =
      ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i *
        LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i)) :
    extensionSum A j ψ z = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * (D.signedSpectrum ψ i).sum := by
  have total := phaseDeckFixed_trace j A desc z ψ odd size
  rw [← (phaseDeckCoordinates k).sum_comp] at total
  simp_rw [← arithmeticDeckCharacter_apply, fixed, Finset.mul_sum] at total
  rw [Finset.sum_comm] at total
  have card : Fintype.card (PhaseDeck k) = Fintype.card k * 2 := by
    rw [Fintype.card_congr (phaseDeckCoordinates k),Fintype.card_prod,Fintype.card_bool]
  have row (i : ℕ) : (∑ g : PhaseDeck k, arithmeticDeckCharacter ψ g *
      ((-1 : ℂ)^i * LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i))) =
      ((Fintype.card k : ℂ)*2) * ((-1 : ℂ)^i * (D.signedSpectrum ψ i).sum) := by
    simp_rw [mul_left_comm (arithmeticDeckCharacter ψ _) ((-1 : ℂ)^i)]
    rw [← Finset.mul_sum,characterFrobenius_trace (D.action i) (arithmeticDeckCharacter ψ) (D.frobenius i) (D.commute i),
      card,Nat.cast_mul,Nat.cast_ofNat]
    rw [signedSpectrum,← Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    ring
  simp_rw [row] at total
  rw [← Finset.mul_sum] at total
  exact mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by norm_num : (2 : ℂ) ≠ 0)) total.symm

end PhaseDeckOperators
end DimensionGrowth.Deligne
