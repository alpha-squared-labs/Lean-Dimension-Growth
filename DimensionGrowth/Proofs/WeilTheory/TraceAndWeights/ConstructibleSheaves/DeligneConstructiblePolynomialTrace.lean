/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleAffineTracePowers
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalPoints
public import TauCeti.RingTheory.KrullDimension.Localization

/-! Powers of the Frobenius on a principal polynomial chart compute
the original phase trace in every extension presenting the chart's points. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticHalving
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem principalPolynomial_dimension_le {F : Type} [Field F] {n : ℕ} (I : Ideal (Poly F n)) (g : Poly F n) :
    ringKrullDim (Localization.Away (Ideal.Quotient.mk I g)) ≤ n := by
  have dim : ringKrullDim (Poly F n ⧸ I) ≤ n := (ringKrullDim_quotient_le I).trans (by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field])
  apply (TauCeti.ringKrullDim_localization_le_iff_height_le
    (S := Localization.Away (Ideal.Quotient.mk I g)) (Submonoid.powers (Ideal.Quotient.mk I g)) n).mpr
  exact fun _ hp _ ↦ (Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top).trans dim

private theorem nontrivial_of_scalarExtension {F E R T : Type} [Field F] [Field E] [Algebra F E]
    [CommRing R] [Nontrivial R] [Algebra F R] [CommRing T] [Algebra E T]
    (e : E ⊗[F] R ≃ₐ[E] T) : Nontrivial T := by
  let : Nontrivial (E ⊗[F] R) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left F E R (algebraMap F R).injective
  exact e.symm.toRingEquiv.toRingHom.domain_nontrivial

variable {k F E : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [NeZero (2 : F)] [NeZero (2 : E)]
    {n : ℕ} (I : Ideal (Poly F n)) (g P Q : Poly F n)
local notation "R₀" => Localization.Away (Ideal.Quotient.mk I g)
local notation "v" => principalPolynomialClass I g
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap F E)
local notation "T₀" => Localization.Away (Ideal.Quotient.mk (I.map (φ)) ((φ) g))
local notation "v₁" => principalPolynomialClass (I.map (φ)) ((φ) g)
variable (unit : IsUnit (principalPolynomialClass I g Q))
    [Algebra F (Alg k)] [Algebra E (Alg k)] [IsScalarTower F E (Alg k)]
    (σ : Alg F ≃ₐ[F] Alg k) (τ : Alg E ≃ₐ[E] Alg k)
    {m : ℕ} (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
    (p a : ℕ) [Fact p.Prime] [CharP F p] [CharP E p] (q : Fintype.card F = p^a)
    (d : ℕ) (q' : Fintype.card E = p^(a*(d+1))) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)
local notation "Y" => {x : Vec E n // extendVec j.toRingHom x ∈ A.domain (extendVec j.toRingHom z)}

def principalPolynomialOperators {L : Type} [Field L] [Fintype L] {d : ℕ} (J : Ideal (Poly L d)) (h f u : Poly L d)
    [Nontrivial (Localization.Away (Ideal.Quotient.mk J h))] (isUnit : IsUnit (principalPolynomialClass J h u))
    (k : Type) [Field k] [Fintype k] [Algebra k L] [NeZero (2:L)]
    (p a : ℕ) [Fact p.Prime] [CharP L p] (q : Fintype.card L = p^a) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) : PhaseDeckOperators k := by
  let chart := Localization.Away (Ideal.Quotient.mk J h)
  let := ((algebraMap L chart).comp (algebraMap k L)).toAlgebra
  let : Algebra.FiniteType L chart := Algebra.FiniteType.trans (S := Poly L d ⧸ J) inferInstance inferInstance
  exact affineUnitDeckOperators k L (principalPolynomialClass J h f) (principalPolynomialClass J h u) isUnit p a q hp ι

include σ τ q' desc unit in
theorem principalPolynomial_trace_signedPowers [Nontrivial (Localization.Away (Ideal.Quotient.mk I g))] {b : ℕ} (bound : A.bounded b)
    (cut : ∀ x : Vec E n, ((∀ f ∈ I, aeval x f = 0) ∧ aeval x g ≠ 0) ↔ extendVec j.toRingHom x ∈ A.domain (extendVec j.toRingHom z))
    (values : ∀ x : Vec E n, extendVec j.toRingHom x ∈ A.domain (extendVec j.toRingHom z) →
      j (aeval x P) = A.value (extendVec j.toRingHom z) (extendVec j.toRingHom x) ∧
      j (aeval x Q) = A.unit (extendVec j.toRingHom z) (extendVec j.toRingHom x))
    (ψ : AddChar k ℂ) :
    extensionSum A j ψ z = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i *
      (((principalPolynomialOperators I g P Q unit k p a q hp ι).signedSpectrum ψ i).map (·^(d+1))).sum := by
  let := ((algebraMap F (R₀)).comp (algebraMap k F)).toAlgebra
  let := ((algebraMap E (T₀)).comp (algebraMap k E)).toAlgebra
  let : SMul E (T₀) := (inferInstance : Algebra E (T₀)).toSMul
  let : SMul k (T₀) := (inferInstance : Algebra k (T₀)).toSMul
  have : IsScalarTower k E (T₀) := IsScalarTower.of_algebraMap_eq' (R := k) (S := E) (A := T₀) rfl
  have : Algebra.FiniteType F (R₀) := Algebra.FiniteType.trans (S := Poly F n ⧸ I) inferInstance inferInstance
  have : Algebra.FiniteType E (T₀) := Algebra.FiniteType.trans (S := Poly E n ⧸ I.map (φ)) inferInstance inferInstance
  let e := polynomialPrincipalChartEquiv I (I.map (φ)) rfl g
  let : Nontrivial (T₀) := nontrivial_of_scalarExtension e
  have h (r : Poly F n) : baseChartRingMap e ((v) r) = (v₁) ((φ) r) :=
    polynomialPrincipalChartEquiv_class I (I.map (φ)) rfl g r
  have scalar (c : k) : baseChartRingMap e (algebraMap k (R₀) c) = algebraMap k (T₀) c :=
    (baseChartRingMap_algebraMap e (algebraMap k F c)).trans
      (congrArg (algebraMap E (T₀)) (IsScalarTower.algebraMap_apply k F E c).symm)
  let points := (principalPolynomialPointsEquiv (L := E) I g).trans (Equiv.subtypeEquivRight cut)
  have vals (x : (R₀) →ₐ[F] E) : j (x ((v) P)) = A.value (extendVec j.toRingHom z) (extendVec j.toRingHom (points x).val) ∧
      j (x ((v) Q)) = A.unit (extendVec j.toRingHom z) (extendVec j.toRingHom (points x).val) := by
    rw [principalPolynomialPointsEquiv_eval,principalPolynomialPointsEquiv_eval]
    exact values (points x).val (points x).property
  exact affineChart_trace_signedPowers e ((v) P) ((v) Q) ((v₁) ((φ) P)) ((v₁) ((φ) Q)) (h P) (h Q) scalar
    unit (h Q ▸ unit.map (baseChartRingMap e)) σ τ j A desc z p a q d q' hp ι
    (principalPolynomial_dimension_le (I.map (φ)) ((φ) g)) bound points vals ψ

end DimensionGrowth.Deligne
