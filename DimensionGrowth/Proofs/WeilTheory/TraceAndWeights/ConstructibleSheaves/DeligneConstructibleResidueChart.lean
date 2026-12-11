/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalBaseChange
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalUnits
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedFibreDeckOperators

/-! The arithmetic coordinate algebra for a principal parameter fibre. Its
scalar extension is the geometric rank chart, with the original coordinate
map and the invertible quadratic parameter. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticHalving
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 65000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Polynomial
variable {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    (J : Ideal (Poly L n)) (N : Ideal (Poly K n))
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap L K)
local notation "π" => Ideal.Quotient.mk J
local notation "π₁" => Ideal.Quotient.mk N
theorem polynomialReduced_closureClass (eqs : J.map (φ) = N) (f : Poly L n) :
    baseChartRingMap ((polynomialChartScalarExtension (E := K) J).trans (Ideal.quotientEquivAlgOfEq K eqs)) ((π) f) = (π₁) ((φ) f) :=
  congrArg (Ideal.quotientEquivAlgOfEq K eqs) (polynomialChartScalarExtension_class (E := K) J f)

def polynomialPrincipalChartEquiv (eqs : J.map (φ) = N) (g : Poly L n) :
    K ⊗[L] Localization.Away ((π) g) ≃ₐ[K] Localization.Away ((π₁) ((φ) g)) :=
  principalChartScalarExtension ((polynomialChartScalarExtension (E := K) J).trans (Ideal.quotientEquivAlgOfEq K eqs)) ((π) g) _ (polynomialReduced_closureClass J N eqs g)

theorem polynomialPrincipalChartEquiv_class (eqs : J.map (φ) = N) (g : Poly L n) (f : Poly L n) :
    baseChartRingMap (polynomialPrincipalChartEquiv J N eqs g)
      (algebraMap _ (Localization.Away ((π) g)) ((π) f)) =
      algebraMap _ (Localization.Away ((π₁) ((φ) g))) ((π₁) ((φ) f)) :=
  (principalChartScalarExtension_class ((polynomialChartScalarExtension (E := K) J).trans (Ideal.quotientEquivAlgOfEq K eqs)) ((π) g) _ (polynomialReduced_closureClass J N eqs g) ((π) f)).trans
    (congrArg _ (polynomialReduced_closureClass J N eqs f))
end Polynomial

variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
    (desc : A.definedOver) (g : Poly (parameterResidueField t) n)
local notation "Ω" => Alg k
local notation "F₀" => ↥(parameterResidueField t)
local notation "S" => A.domain t
local notation "V" => vanishingIdeal Ω (S)
local notation "I" => residueClosureIdeal A t
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap F₀ Ω)
local notation "π" => Ideal.Quotient.mk (I)
local notation "π₁" => Ideal.Quotient.mk (V)

abbrev residuePrincipalRing := Localization.Away ((π) g)
abbrev geometricPrincipalRing := Localization.Away ((π₁) ((φ) g))

/-- Exact geometric scalar extension of the principal chart. -/
def residuePrincipalChartEquiv (desc : A.definedOver) (g : Poly F₀ n) :=
  polynomialPrincipalChartEquiv (I) (V) (residueClosureIdeal_map A t desc) g

abbrev principalPolynomialClass {L : Type} [Field L] {n : ℕ} (J : Ideal (Poly L n)) (h f : Poly L n) :
    Localization.Away (Ideal.Quotient.mk J h) :=
  algebraMap (Poly L n ⧸ J) (Localization.Away (Ideal.Quotient.mk J h)) (Ideal.Quotient.mk J f)

theorem residuePrincipalChartEquiv_class (desc : A.definedOver) (g : Poly F₀ n) (f : Poly F₀ n) :
    baseChartRingMap (residuePrincipalChartEquiv A t desc g) (principalPolynomialClass (I) g f) =
      principalPolynomialClass (V) ((φ) g) ((φ) f) :=
  polynomialPrincipalChartEquiv_class (I) (V) (residueClosureIdeal_map A t desc) g f

/-- A unit on the geometric scalar extension was already a unit on the
arithmetic affine chart. The test uses all geometric residue points. -/
theorem unit_of_chartBaseChange {E K D T : Type} [Field E] [Field K] [IsAlgClosed K]
    [Algebra E K] [CommRing D] [Algebra E D] [Algebra.FiniteType E D] [CommRing T] [Algebra K T]
    (e : K ⊗[E] D ≃ₐ[K] T) (v : D) (unit : IsUnit (baseChartRingMap e v)) : IsUnit v := by
  apply @isUnit_of_geometricValues E K D _ _ _ _ _ _ _ v
  intro f
  let ψ : K ⊗[E] D →ₐ[K] K := Algebra.TensorProduct.lift (AlgHom.id K K) f (fun _ _ ↦ Commute.all _ _)
  have h := (unit.map (ψ.comp e.symm.toAlgHom)).ne_zero
  change ψ (e.symm (e ((1 : K) ⊗ₜ[E] v))) ≠ 0 at h
  rw [e.symm_apply_apply] at h
  change (1 : K) * f v ≠ 0 at h
  simpa only [one_mul] using h

end DimensionGrowth.Deligne
