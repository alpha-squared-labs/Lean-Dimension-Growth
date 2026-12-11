/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePrincipalChartTrace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitChartSpectrum

/-! An arithmetic chart representing the phase points over an extension
computes its original sum with powers of the smaller field's eigenvalues. -/
public noncomputable section
open AlgebraicGeometry MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticHalving
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k F E R T : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra k F] [Algebra k E] [Algebra F E] [NeZero (2 : F)] [NeZero (2 : E)]
    [CommRing R] [Nontrivial R] [Algebra k R] [Algebra F R] [Algebra.FiniteType F R]
    [CommRing T] [Nontrivial T] [Algebra k T] [Algebra E T] [Algebra.FiniteType E T] [IsScalarTower k E T]
    (e : E ⊗[F] R ≃ₐ[E] T) (r s : R) (u v : T) (hr : baseChartRingMap e r = u) (hs : baseChartRingMap e s = v)
    (scalars : ∀ c : k, baseChartRingMap e (algebraMap k R c) = algebraMap k T c)
    (unit : IsUnit s) (unit' : IsUnit v)
    [Algebra F (Alg k)] [Algebra E (Alg k)] [IsScalarTower F E (Alg k)]
    (σ : Alg F ≃ₐ[F] Alg k) (τ : Alg E ≃ₐ[E] Alg k)
    {m n : ℕ} (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
    (p a : ℕ) [Fact p.Prime] [CharP F p] [CharP E p] (q : Fintype.card F = p^a)
    (d : ℕ) (q' : Fintype.card E = p^(a*(d+1))) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)
local notation "D" => affineUnitDeckOperators k F r s unit p a q hp ι
local notation "C" => affineUnitDeckOperators k E u v unit' p (a*(d+1)) q' hp ι
local notation "Y" => {x : Vec E n // extendVec j.toRingHom x ∈ A.domain (extendVec j.toRingHom z)}

include hr hs scalars σ τ unit' q' desc in
theorem affineChart_trace_signedPowers (dim : ringKrullDim T ≤ n) {b : ℕ} (size : A.bounded b)
    (points : (R →ₐ[F] E) ≃ (Y))
    (values : ∀ x : R →ₐ[F] E, j (x r) = A.value (extendVec j.toRingHom z) (extendVec j.toRingHom (points x).val) ∧
      j (x s) = A.unit (extendVec j.toRingHom z) (extendVec j.toRingHom (points x).val))
    (ψ : AddChar k ℂ) :
    extensionSum A j ψ z = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * (((D).signedSpectrum ψ i).map (·^(d+1))).sum := by
  let b : (T →ₐ[E] E) ≃ (R →ₐ[F] E) :=
    (AlgEquiv.arrowCongr e.symm AlgEquiv.refl).trans (Algebra.TensorProduct.liftEquivRight F E R E).symm
  have ev (x : T →ₐ[E] E) (v₀ : R) : b x v₀ = x (baseChartRingMap e v₀) := rfl
  have vals (x : T →ₐ[E] E) :
      j (x u) = A.value (extendVec j.toRingHom z) (extendVec j.toRingHom (points (b x)).val) ∧
      j (x v) = A.unit (extendVec j.toRingHom z) (extendVec j.toRingHom (points (b x)).val) := by
    simpa only [ev,hr,hs] using values (b x)
  have count := (unitChart_allTranslatedTraces k E u v unit' j p (a*(d+1)) q' hp ι).2.2
  have fixed (g : PhaseDeck k) : (Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) : ℂ) =
      ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ ((C).action i g ∘ₗ (C).frobenius i) := by
    let c := deckTwistCoordinates j (phaseDeckCoordinates k g)
    rw [← Nat.card_congr (translatedLiftsOfPointEquiv j A desc z (b.trans points) (fun x ↦ x u) (fun x ↦ x v) vals _ c)]
    exact count g c n dim
  have : CharP k p := (algebraMap k E).charP (algebraMap k E).injective p
  rw [(C).signedSpectrum_trace j A desc z ψ ((ringChar.eq k p) ▸ hp.symm) size fixed]
  apply Finset.sum_congr rfl
  intro i _
  rw [affineUnitDeckOperators_signedSpectrum_fieldExtension e r s u v hr hs scalars unit unit' σ τ p a q d q' hp ι ψ i]

end DimensionGrowth.Deligne
