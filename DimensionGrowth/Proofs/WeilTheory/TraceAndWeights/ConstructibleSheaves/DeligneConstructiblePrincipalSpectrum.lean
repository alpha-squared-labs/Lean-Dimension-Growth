/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRealization
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueTrace

/-! The residual finite-field signed spectrum of a principal phase fibre
has exactly the original shared geometric multiplicities. -/
public noncomputable section
open AlgebraicGeometry MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier EllipticHalving
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev polynomialLocalizationAlgebra {F : Type} [Field F] {n : ℕ} (J : Ideal (Poly F n)) (g : Poly F n) :
    Algebra F (Localization.Away (Ideal.Quotient.mk J g)) := inferInstance

private theorem residueChart_finiteType {F : Type} [Field F] {n : ℕ} (I : Ideal (Poly F n)) (g : Poly F n) :
    Algebra.FiniteType F (Localization.Away (Ideal.Quotient.mk I g)) :=
  Algebra.FiniteType.trans (S := Poly F n ⧸ I) inferInstance inferInstance

/-- The same arithmetic operators work for every character and every
cohomological degree, including repeated eigenvalues. -/
theorem residuePrincipalFibre_rankWeightsTrace {k : Type} [Field k] [Fintype k] {m n : ℕ} (H : EtaleData)
    (ι : Coeff →+* ℂ) (A : Phase k m n) (t : Vec (Alg k) m) (desc : A.definedOver)
    (M : ConstructiblePhaseModel (k := k) (A.domain t) (A.value t))
    (U : ConstructiblePhaseModel (k := k) (A.domain t) (A.unit t))
    (g : Poly (parameterResidueField t) n)
    (principal : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t)), z.val ∈ A.domain t ↔
      eval z.val (MvPolynomial.map (algebraMap (parameterResidueField t) (Alg k)) g) ≠ 0)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain t, A.unit t x ≠ 0) :
    ∃ D : PhaseDeckOperators k, (∀ (ψ : AddChar k ℂ) (i : ℕ),
      (H.withGeometricRanks ι).rank A ψ t i = (D.signedSpectrum ψ i).card ∧
      ∀ α ∈ D.signedSpectrum ψ i, ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ α ∧
        ‖α‖ = (Fintype.card (parameterResidueField t) : ℝ)^((w : ℝ)/2)) ∧
      ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] (j : E →ₐ[k] Alg k) (z : Vec E m),
        extendVec j.toRingHom z = t → ∀ {b : ℕ}, A.bounded b → ∀ ψ : AddChar k ℂ,
          extensionSum A j ψ z = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i *
            (((D.signedSpectrum ψ i).map (·^(parameterExtensionDegree j z))).sum) := by
  let F := parameterResidueField t
  let I := residueClosureIdeal A t
  let V := vanishingIdeal (Alg k) (A.domain t)
  let R := residuePrincipalRing A t g
  let B := geometricPrincipalRing A t g
  let φ := MvPolynomial.map (σ := Fin n) (algebraMap F (Alg k))
  let e := residuePrincipalChartEquiv A t desc g
  let : Algebra F R := polynomialLocalizationAlgebra I g
  let : Algebra (Alg k) B := polynomialLocalizationAlgebra V (φ g)
  let μ : fourierComponentRing (A.domain t) →+* B := algebraMap (fourierComponentRing (A.domain t)) B
  let v (p : Poly F n) : R := principalPolynomialClass I g p
  let := ((algebraMap F R).comp (algebraMap k F)).toAlgebra
  let := ((algebraMap (Alg k) B).comp (algebraMap k (Alg k))).toAlgebra
  let : SMul F R := (inferInstance : Algebra F R).toSMul
  let : SMul k R := (inferInstance : Algebra k R).toSMul
  let : Module F R := Algebra.toModule
  have : IsScalarTower k F R := IsScalarTower.of_algebraMap_eq' (R := k) (S := F) (A := R) rfl
  have : Algebra.FiniteType F R := residueChart_finiteType I g
  have : Nontrivial B := M.principalChart_nontrivial (φ g) principal
  have : Nontrivial R := (baseChartRingMap e).domain_nontrivial
  obtain ⟨P,Q,hP,hQ⟩ := residueModel_parameters A t desc M U
  have hr : baseChartRingMap e (v P) = μ M.phase := (residuePrincipalChartEquiv_class A t desc g P).trans (congrArg μ hP)
  have hs : baseChartRingMap e (v Q) = μ U.phase := (residuePrincipalChartEquiv_class A t desc g Q).trans (congrArg μ hQ)
  have unit := unit_of_chartBaseChange e (v Q) (hs ▸ U.principalChart_phaseUnit (φ g) principal nz)
  have scalars (c : k) : baseChartRingMap e (algebraMap k R c) = algebraMap (Alg k) B (algebraMap k (Alg k) c) :=
    baseChartRingMap_algebraMap e (algebraMap k F c)
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have card := FiniteField.card F p
  have : Fact p.Prime := ⟨card.choose_spec.1⟩
  have hp : 2 ≠ p := by
    change 2 ≠ ringChar F
    rw [← Algebra.ringChar_eq k F]
    exact odd.symm
  have : NeZero (2 : F) := ⟨Ring.two_ne_zero hp.symm⟩
  have : IsAlgClosure F (Alg k) := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Alg k) F⟩
  let emb := ι.comp (algebraMap ℚ_[2] Coeff)
  let D := affineUnitDeckOperators k F (v P) (v Q) unit p card.choose card.choose_spec.2 hp emb
  have wt := (unitChart_allTranslatedTraces k F (v P) (v Q) unit F.val p card.choose card.choose_spec.2 hp emb).2.1
  refine ⟨D,?_,?_⟩
  · intro ψ i
    refine ⟨?_,wt ψ i⟩
    obtain ⟨J,rank⟩ := principalGeometricRank_character H ι A ψ t M U (φ g) principal odd nz
    have : Algebra.FiniteType (Alg k) B := residueChart_finiteType V (φ g)
    exact (rank i).trans (affineSignedSpectrum_card_of_baseChange e (v P) (v Q) unit (μ M.phase) (μ U.phase) J
      p card.choose card.choose_spec.2 hp ι ψ (IsAlgClosure.equiv F (Alg F) (Alg k)) scalars hr hs i).symm

  · intro E _ _ _ j z eq b bound ψ
    subst t
    exact residuePrincipal_tracePowers j A desc z M U g P Q principal hP hQ unit p card.choose
      card.choose_spec.2 hp bound emb ψ

theorem residuePrincipalFibre_rankAndWeights {k : Type} [Field k] [Fintype k] {m n : ℕ} (H : EtaleData)
    (ι : Coeff →+* ℂ) (A : Phase k m n) (t : Vec (Alg k) m) (desc : A.definedOver)
    (M : ConstructiblePhaseModel (k := k) (A.domain t) (A.value t))
    (U : ConstructiblePhaseModel (k := k) (A.domain t) (A.unit t))
    (g : Poly (parameterResidueField t) n)
    (principal : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t)), z.val ∈ A.domain t ↔
      eval z.val (MvPolynomial.map (algebraMap (parameterResidueField t) (Alg k)) g) ≠ 0)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain t, A.unit t x ≠ 0) :
    ∃ D : PhaseDeckOperators k, ∀ (ψ : AddChar k ℂ) (i : ℕ),
      (H.withGeometricRanks ι).rank A ψ t i = (D.signedSpectrum ψ i).card ∧
      ∀ α ∈ D.signedSpectrum ψ i, ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ α ∧
        ‖α‖ = (Fintype.card (parameterResidueField t) : ℝ)^((w : ℝ)/2) := by
  obtain ⟨D,r,_⟩ := residuePrincipalFibre_rankWeightsTrace H ι A t desc M U g principal odd nz
  exact ⟨D,r⟩

end DimensionGrowth.Deligne
