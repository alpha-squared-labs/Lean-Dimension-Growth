/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePrincipalPhaseChart
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedFibreDeckOperators

/-! On a principal chart, both translated root equations can be counted
on the affine coordinate ring, with the dimension bound of the original
ambient space. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    {m n : ℕ} (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "rat" => {y : Vec E n // extendVec j.toRingHom y ∈ A.domain (t)}

/-- A parametrization of the rational base points preserving the two phase
values lifts to all translated fixed points. The point type may itself be
a disjoint union of chart point types. -/
def translatedLiftsOfPointEquiv {Y : Type} (base : Y ≃ rat) (f u : Y → E)
    (values : ∀ x, j (f x) = A.value (t) (extendVec j.toRingHom (base x).val) ∧
      j (u x) = A.unit (t) (extendVec j.toRingHom (base x).val))
    (g : k × Bool) (D : DeckTwistCoordinates j g) :
    (Σ x : Y, {v : E // v^Fintype.card k-v = f x-D.offset} ×
      {w : E // D.scale*w^2 = u x}) ≃ phaseTranslatedLifts j A desc z g := by
  have inv (a : E) : geometricValue j (j a) = a := Function.leftInverse_invFun j.injective a
  let eqv : (Σ x : Y, {v : E // v^Fintype.card k-v = f x-D.offset} ×
      {w : E // D.scale*w^2 = u x}) ≃ rationalDeckTwistPoints j A z g D :=
    Equiv.sigmaCongr base fun x ↦
      (Equiv.subtypeEquivRight fun _ ↦ by rw [← (values x).1,inv]).prodCongr
        (Equiv.subtypeEquivRight fun _ ↦ by rw [← (values x).2,inv])
  exact eqv.trans (rationalDeckTwistEquiv j A desc z g D)

variable (C : Chart E n) (P Q : Poly E (n+1))
local notation "r" => principalChartPolynomial C P
local notation "s" => principalChartPolynomial C Q

/-- The affine localized chart and the original phase have identical
translated fixed points for every deck element. -/
def principalChart_twistEquiv
    (cut : ∀ y : Vec E n, onPrincipalChart C y ↔ extendVec j.toRingHom y ∈ A.domain (t))
    (values : ∀ y : Vec E n, onPrincipalChart C y →
      j (aeval (principalInversePoint C y) P) = A.value (t) (extendVec j.toRingHom y) ∧
      j (aeval (principalInversePoint C y) Q) = A.unit (t) (extendVec j.toRingHom y))
    (g : k × Bool) (D : DeckTwistCoordinates j g) :
    (Σ x : chartRing C →ₐ[E] E, {v : E // v^Fintype.card k-v = x (r)-D.offset} ×
      {w : E // D.scale*w^2 = x (s)}) ≃ phaseTranslatedLifts j A desc z g := by
  let base : (chartRing C →ₐ[E] E) ≃ rat := (principalChartPointsEquiv C).trans (Equiv.subtypeEquivRight cut)
  refine translatedLiftsOfPointEquiv j A desc z (Y := chartRing C →ₐ[E] E) base (fun x ↦ x (r)) (fun x ↦ x (s)) ?_ g D
  intro x
  rw [principalChartPolynomial_eval,principalChartPolynomial_eval]
  exact values _ (principalChartPointsEquiv C x).property

/-- One affine chart gives all signed traces and integral weights of the
original phase, using the original dimension even after adjoining the inverse
coordinate. The operators are those of the finite étale two-root cover. -/
theorem principalChart_signedTraceAndWeights [Nontrivial (chartRing C)] (unit : IsUnit (s))
    {b : ℕ} (size : A.bounded b)
    (cut : ∀ y : Vec E n, onPrincipalChart C y ↔ extendVec j.toRingHom y ∈ A.domain (t))
    (values : ∀ y : Vec E n, onPrincipalChart C y →
      j (aeval (principalInversePoint C y) P) = A.value (t) (extendVec j.toRingHom y) ∧
      j (aeval (principalInversePoint C y) Q) = A.unit (t) (extendVec j.toRingHom y))
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
    (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ) :
    ∃ D : PhaseDeckOperators k,
      (∀ i α, (D.frobenius i).charpoly.IsRoot α → CompactWeightSource E ι i α) ∧
      (∀ g : PhaseDeck k, (Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) : ℂ) =
        ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i)) ∧
      ∀ ψ : AddChar k ℂ,
        (extensionSum A j ψ z = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * (D.signedSpectrum ψ i).sum) ∧
        ∀ i α, α ∈ D.signedSpectrum ψ i → ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ α ∧
          ‖α‖ = (Fintype.card E : ℝ)^((w : ℝ)/2) := by
  have : Algebra.FiniteType E (chartRing C) := Algebra.FiniteType.trans
    (S := Poly E n ⧸ chartEquations C) inferInstance inferInstance
  have : NeZero (2 : E) := ⟨Ring.two_ne_zero ((ringChar.eq E p) ▸ hp.symm)⟩
  let model := affineUnitDeckOperators k E (r) (s) unit p e card hp ι
  obtain ⟨source,weight,count⟩ := unitChart_allTranslatedTraces k E (r) (s) unit j p e card hp ι
  have fixed (g : PhaseDeck k) :
      (Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) : ℂ) =
        ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (model.action i g ∘ₗ model.frobenius i) := by
    let coords := deckTwistCoordinates j (phaseDeckCoordinates k g)
    rw [← Nat.card_congr (principalChart_twistEquiv j A desc z C P Q cut values _ coords)]
    exact count g coords n (principalChart_dimension_le C)
  have : CharP k p := (algebraMap k E).charP (algebraMap k E).injective p
  exact ⟨model,source,fixed,fun ψ ↦
    ⟨model.signedSpectrum_trace j A desc z ψ ((ringChar.eq k p) ▸ hp.symm) size fixed,weight ψ⟩⟩

end DimensionGrowth.Deligne
