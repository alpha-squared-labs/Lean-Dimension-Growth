/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryProjector

/-! Each of the two projected affine counts in excision is given by powers
of the Frobenius over the field of definition of the chart. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticHalving
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange
variable {F E R T : Type} [Field F] [Field E] [Algebra F E]
    [CommRing R] [Algebra F R] [CommRing T] [Algebra E T] (e : E ⊗[F] R ≃ₐ[E] T)

include e in
private theorem scalarExtension_nontrivial [Nontrivial R] : Nontrivial T := by
  let : Nontrivial (E ⊗[F] R) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left F E R (algebraMap F R).injective
  exact e.symm.toRingEquiv.toRingHom.domain_nontrivial

private def scalarExtension_points : (T →ₐ[E] E) ≃ (R →ₐ[F] E) :=
  (AlgEquiv.arrowCongr e.symm AlgEquiv.refl).trans (Algebra.TensorProduct.liftEquivRight F E R E).symm
private theorem scalarExtension_eval (x : T →ₐ[E] E) (r : R) :
    scalarExtension_points e x r = x (baseChartRingMap e r) := rfl
end BaseChange

theorem polynomialUnitClass {F : Type} [Field F] {n : ℕ} (I : Ideal (Poly F n)) (Q : Poly F n) :
    IsUnit (principalPolynomialClass I Q Q) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Ideal.Quotient.mk I Q)) _

variable {k F E : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [NeZero (2 : F)] [NeZero (2 : E)]
    {n : ℕ} (I : Ideal (Poly F n)) (P Q : Poly F n)
local notation "R₀" => Localization.Away (Ideal.Quotient.mk I Q)
local notation "v" => principalPolynomialClass I Q
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap F E)
local notation "T₀" => Localization.Away (Ideal.Quotient.mk (I.map (φ)) ((φ) Q))
local notation "v₁" => principalPolynomialClass (I.map (φ)) ((φ) Q)
variable [Algebra F (Alg k)] [Algebra E (Alg k)] [IsScalarTower F E (Alg k)]
    (σ : Alg F ≃ₐ[F] Alg k) (τ : Alg E ≃ₐ[E] Alg k) (j : E →ₐ[k] Alg k)
    (p a : ℕ) [Fact p.Prime] [CharP F p] [CharP E p] (q : Fintype.card F = p^a)
    (d : ℕ) (q' : Fintype.card E = p^(a*(d+1))) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)

include σ τ q' in
theorem polynomialProjectedCount_tracePowers [Nontrivial (Localization.Away (Ideal.Quotient.mk I Q))] (ψ : AddChar k ℂ) :
    polynomialProjectedCount j I P Q ψ = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i *
      (((principalPolynomialOperators I Q P Q (polynomialUnitClass I Q) k p a q hp ι).signedSpectrum ψ i).map (·^(d+1))).sum := by
  let := ((algebraMap F (R₀)).comp (algebraMap k F)).toAlgebra
  let := ((algebraMap E (T₀)).comp (algebraMap k E)).toAlgebra
  let : SMul E (T₀) := (inferInstance : Algebra E (T₀)).toSMul
  let : SMul k (T₀) := (inferInstance : Algebra k (T₀)).toSMul
  have : IsScalarTower k E (T₀) := IsScalarTower.of_algebraMap_eq' (R := k) (S := E) (A := T₀) rfl
  have : Algebra.FiniteType F (R₀) := Algebra.FiniteType.trans (S := Poly F n ⧸ I) inferInstance inferInstance
  have : Algebra.FiniteType E (T₀) := Algebra.FiniteType.trans (S := Poly E n ⧸ I.map (φ)) inferInstance inferInstance
  let e := polynomialPrincipalChartEquiv I (I.map (φ)) rfl Q
  let : Nontrivial (T₀) := scalarExtension_nontrivial e
  have h (r : Poly F n) : baseChartRingMap e ((v) r) = (v₁) ((φ) r) :=
    polynomialPrincipalChartEquiv_class I (I.map (φ)) rfl Q r
  have scalar (c : k) : baseChartRingMap e (algebraMap k (R₀) c) = algebraMap k (T₀) c :=
    (baseChartRingMap_algebraMap e (algebraMap k F c)).trans
      (congrArg (algebraMap E (T₀)) (IsScalarTower.algebraMap_apply k F E c).symm)
  let b := scalarExtension_points e
  let eqv := b.trans (principalPolynomialPointsEquiv I Q)
  have val (x : (T₀) →ₐ[E] E) (r : Poly F n) : x ((v₁) ((φ) r)) = aeval (eqv x).val r := by
    rw [← h r,← scalarExtension_eval]
    exact principalPolynomialPointsEquiv_eval I Q (b x) r
  let u := polynomialUnitClass (I.map (φ)) ((φ) Q)
  let D := affineUnitDeckOperators k E ((v₁) ((φ) P)) ((v₁) ((φ) Q)) u p (a*(d+1)) q' hp ι
  have count := (unitChart_allTranslatedTraces k E ((v₁) ((φ) P)) ((v₁) ((φ) Q)) u j p (a*(d+1)) q' hp ι).2.2
  have fixed (g : PhaseDeck k) :
      let c := deckTwistCoordinates j (phaseDeckCoordinates k g)
      (Nat.card (polynomialChartTwistPoints I P Q (Fintype.card k) c.offset c.scale) : ℂ) =
        ∑ i ∈ Finset.range (2*n+1), (-1:ℂ)^i * LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i) := by
    let c := deckTwistCoordinates j (phaseDeckCoordinates k g)
    rw [← count g c n (principalPolynomial_dimension_le (I.map (φ)) ((φ) Q))]
    apply congrArg Nat.cast
    apply Nat.card_congr
    symm
    apply Equiv.sigmaCongr eqv
    intro x
    exact (Equiv.subtypeEquivRight fun _ ↦ by rw [val]).prodCongr (Equiv.subtypeEquivRight fun _ ↦ by rw [val])
  unfold polynomialProjectedCount
  simp_rw [fixed]
  rw [phaseDeck_projectedTrace]
  apply Finset.sum_congr rfl
  intro i _
  rw [affineUnitDeckOperators_signedSpectrum_fieldExtension e ((v) P) ((v) Q) _ _ (h P) (h Q) scalar
    (polynomialUnitClass I Q) u σ τ p a q d q' hp ι ψ i]
  rfl

/-- The arithmetic spectrum of an affine unit chart, with empty schemes
contributing the empty multiset in each degree. -/
def polynomialUnitSpectrum (ψ : AddChar k ℂ) (i : ℕ) : Multiset ℂ := by
  classical
  exact if nonempty : Nontrivial (R₀) then (principalPolynomialOperators I Q P Q (polynomialUnitClass I Q) k p a q hp ι).signedSpectrum ψ i else 0

include σ τ q' in
theorem polynomialProjectedCount_allPowers (ψ : AddChar k ℂ) :
    polynomialProjectedCount j I P Q ψ = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i *
      ((polynomialUnitSpectrum I P Q p a q hp ι ψ i).map (·^(d+1))).sum := by
  classical
  by_cases nonempty : Nontrivial (R₀)
  · have := nonempty
    simpa only [polynomialUnitSpectrum,dite_eq_left nonempty] using
      polynomialProjectedCount_tracePowers I P Q σ τ j p a q d q' hp ι ψ
  · have empty (b c : E) : IsEmpty (polynomialChartTwistPoints I P Q (Fintype.card k) b c) := by
      refine ⟨fun x ↦ nonempty ?_⟩
      exact ((principalPolynomialPointsEquiv (L := E) I Q).symm x.1).toRingHom.domain_nontrivial
    simp [polynomialProjectedCount,projectedTwistCount,polynomialUnitSpectrum,nonempty]

end DimensionGrowth.Deligne
