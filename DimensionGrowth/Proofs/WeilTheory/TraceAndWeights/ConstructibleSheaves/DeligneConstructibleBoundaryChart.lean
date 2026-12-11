/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryIdeal
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueChart
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUnitInterior

/-! The entire open support over the residue field, inside a single affine
chart where the quadratic parameter is a unit. Its geometric scalar
extension is the open used by the signed compact model. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory Topology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open FourierConstructibleCurve EllipticHalving
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 65000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem equationExterior_preimage {C B T : Type} [CommRing C] [CommRing B] [CommRing T]
    (φ : C →+* B) (h : B →+* T) (J : Ideal C) :
    (Spec.map (CommRingCat.ofHom h)) ⁻¹ᵁ (equationExterior φ J) = equationExterior (h.comp φ) J := by
  ext p
  change (¬ J.map φ ≤ p.asIdeal.comap h) ↔ ¬ J.map (h.comp φ) ≤ p.asIdeal
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_map]

theorem equationExterior_map {C B T : Type} [CommRing C] [CommRing B] [CommRing T]
    (φ : C →+* B) (h : B →+* T) (J : Ideal C) :
    equationExterior (h.comp φ) J = equationExterior h (J.map φ) := by
  apply SetLike.coe_injective
  change (PrimeSpectrum.zeroLocus (J.map (h.comp φ) : Set T))ᶜ = _
  rw [← Ideal.map_map]
  rfl

def localizedPolynomialMap {F : Type} [Field F] {n : ℕ} (I : Ideal (Poly F n)) (g : Poly F n) :
    Poly F n →+* Localization.Away (Ideal.Quotient.mk I g) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk I)

abbrev boundaryChartAwayAlgebra {F : Type} [Field F] {d : ℕ} (J : Ideal (Poly F d)) (g : Poly F d) :
    Algebra F (Localization.Away (Ideal.Quotient.mk J g)) := inferInstance

abbrev boundaryClassAlgebra {F : Type} [Field F] {d : ℕ} (J : Ideal (Poly F d)) (g : Poly F d ⧸ J) :
    Algebra F (Localization.Away g) := inferInstance

section Polynomial
variable {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    (J : Ideal (Poly L n)) (N : Ideal (Poly K n)) (eqs : J.map (MvPolynomial.map (algebraMap L K)) = N)
    (q : Poly L n) (s : Poly K n ⧸ N)
    (unit_eq : Ideal.Quotient.mk N (MvPolynomial.map (algebraMap L K) q) = s)
local notation "e" => (polynomialChartScalarExtension (E := K) J).trans (Ideal.quotientEquivAlgOfEq K eqs)
def polynomialAwayClassEquiv : K ⊗[L] Localization.Away (Ideal.Quotient.mk J q) ≃ₐ[K] Localization.Away s :=
  principalChartScalarExtension (e) (Ideal.Quotient.mk J q) s ((polynomialReduced_closureClass J N eqs q).trans unit_eq)

theorem polynomialAwayClassEquiv_class (f : Poly L n) :
    baseChartRingMap (polynomialAwayClassEquiv J N eqs q s unit_eq) (principalPolynomialClass J q f) =
      algebraMap _ (Localization.Away s) (Ideal.Quotient.mk N (MvPolynomial.map (algebraMap L K) f)) :=
  (principalChartScalarExtension_class (e) (Ideal.Quotient.mk J q) s _ (Ideal.Quotient.mk J f)).trans
    (congrArg _ (polynomialReduced_closureClass J N eqs f))
end Polynomial

section Residue
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "F₀" => ↥(parameterResidueField t)
local notation "Dom" => A.domain t
local notation "V" => vanishingIdeal Ω (Dom)
local notation "I" => residueClosureIdeal A t
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap F₀ Ω)
local notation "π₁" => Ideal.Quotient.mk (V)
variable (desc : A.definedOver) (Q : Poly (parameterResidueField t) n)
    {u : Vec (Alg k) n → Alg k} (U : ConstructiblePhaseModel (k := k) (A.domain t) u)
    (hQ : Ideal.Quotient.mk (vanishingIdeal (Alg k) (A.domain t)) (MvPolynomial.map (algebraMap (parameterResidueField t) (Alg k)) Q) = U.phase)
local notation "R₀" => residuePrincipalRing A t Q
local notation "B₁" => U.unitChart
local notation "e₀" => (polynomialChartScalarExtension (E := Ω) (I)).trans
  (Ideal.quotientEquivAlgOfEq Ω (residueClosureIdeal_map A t desc))
local notation "cl" => fourierComponentRing (Dom)
local instance boundaryChartSourceAlgebra : Algebra F₀ (R₀) := boundaryChartAwayAlgebra (I) Q
local instance boundaryChartSourceModule : Module F₀ (R₀) := Algebra.toModule
local instance boundaryChartTargetAlgebra : Algebra Ω (B₁) := boundaryClassAlgebra (V) U.phase

/-- Scalar extension to the original signed unit chart with its specified
phase function, even when its open support is nonaffine. -/
def residueSignedChartEquiv : Ω ⊗[F₀] (R₀) ≃ₐ[Ω] (B₁) :=
  polynomialAwayClassEquiv (I) (V) (residueClosureIdeal_map A t desc) Q U.phase hQ

theorem residueSignedChartEquiv_class (f : Poly F₀ n) :
    baseChartRingMap (R := F₀) (S := Ω) (residueSignedChartEquiv A t desc Q U hQ)
      (principalPolynomialClass (I) Q f) = algebraMap (cl) (B₁) ((π₁) ((φ) f)) :=
  polynomialAwayClassEquiv_class (I) (V) (residueClosureIdeal_map A t desc) Q U.phase hQ f

/-- A single open in an affine residual unit chart. Its closed complement
is cut out by the image of the descended boundary ideal. -/
def residueSignedSupportOpen :=
  equationExterior (localizedPolynomialMap (I) Q) (residueBoundaryIdeal A t)

theorem residueSignedSupportOpen_baseChange :
    (Spec.map (CommRingCat.ofHom (baseChartRingMap (R := F₀) (S := Ω) (residueSignedChartEquiv A t desc Q U hQ)))) ⁻¹ᵁ
      (residueSignedSupportOpen A t Q) = U.unitChartInterior := by
  let j := Spec.algebraMap (cl) (B₁)
  have hj : U.unitChartInterior = j ⁻¹ᵁ U.interiorOpen := by
    apply SetLike.coe_injective
    change interior (j.base ⁻¹' U.locus) = j.base ⁻¹' interior U.locus
    exact (j.isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage j.continuous _).symm
  let h := baseChartRingMap (R := F₀) (S := Ω) (residueSignedChartEquiv A t desc Q U hQ)
  have eq : h.comp (localizedPolynomialMap (I) Q) =
      ((algebraMap (cl) (B₁)).comp (π₁)).comp (φ) :=
    RingHom.ext (residueSignedChartEquiv_class A t desc Q U hQ)
  unfold residueSignedSupportOpen
  rw [hj,actualInterior_eq_boundaryExterior U]
  change (Spec.map (CommRingCat.ofHom h)) ⁻¹ᵁ _ = (Spec.map (CommRingCat.ofHom (algebraMap (cl) (B₁)))) ⁻¹ᵁ _
  rw [equationExterior_preimage,equationExterior_preimage,eq,equationExterior_map (φ),residueBoundaryIdeal_map A t desc]
end Residue
end DimensionGrowth.Deligne
