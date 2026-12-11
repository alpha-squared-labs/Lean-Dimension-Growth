/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialFibrePowers
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleRowCount
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePolynomialSpectrum
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialSupportRows
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryPowers

/-! The Frobenius on a polynomial unit chart with its actual support selector computes
its projected point count over every finite extension of its field of definition. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Deligne
open scoped ZeroObject
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (P Q : Poly F n) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F=p^q) (hp : 2 ≠ p)
local notation "Λ" => Integral k
local notation "chartRing" I:arg => Localization.Away (Ideal.Quotient.mk I Q)
local notation "X" I:arg => Spec (.of (chartRing I))
local notation "up" I:arg => sheafCompose (X I).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "g" I:arg => localizedPolynomialMap I Q
local notation "cls" I:arg => principalPolynomialClass I Q
local notation "chart" I:arg => Spec.map (CommRingCat.ofHom (g I))
local notation "π" I:arg => Spec.algebraMap F (chartRing I)

local instance extensionPolynomialUnitKAlgebra (I : Ideal (Poly F n)) : Algebra k (chartRing I) :=
  ((algebraMap F (chartRing I)).comp (algebraMap k F)).toAlgebra

local instance extensionPolynomialUnitFAlgebra (I : Ideal (Poly F n)) : Algebra F (chartRing I) := boundaryChartAwayAlgebra I Q

local instance extensionPolynomialUnitFinitelyGenerated (I : Ideal (Poly F n)) : Algebra.FiniteType F (chartRing I) :=
  Algebra.FiniteType.trans (S := Poly F n ⧸ I) inferInstance inferInstance

local notation "tower" I:arg => polynomialChartSignedTower (k:=k) P Q odd I
local notation "ft" f:arg J:arg i:arg => compactSupportSheafFrobenius (Λ) f J (Alg F) p q card i
local notation "cp" D:arg f:arg J:arg i:arg => compactFrobeniusRoots ι ψ (Functor.whiskerLeft (D ⋙ sheafCompose _ (ModuleCat.uliftFunctor.{1,0} (Λ))) (ft f J (i:ℤ)))
local notation "selector" I:arg a:arg => ((polynomialSupportTree a).pull (chart I)).selector (Λ)
local notation "row" => Ideal (Poly F n) × Bool

variable {E : Type} [Field E] [Fintype E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [NeZero (2:F)] [NeZero (2:E)]
  [Algebra F (Alg k)] [Algebra E (Alg k)] [IsScalarTower F E (Alg k)] (σ : Alg F ≃ₐ[F] Alg k) (τ : Alg E ≃ₐ[E] Alg k)
  (j : E →ₐ[k] Alg k) [CharP E p] (d : ℕ) (qE : Fintype.card E=p^(q*(d+1)))
local notation "emb" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "value" I:arg => polynomialProjectedCount j I P Q ψ
local notation "num" I:arg i:arg => polynomialUnitSpectrum I P Q p q card hp (emb) ψ i

omit [Fintype F] [Algebra k F] [IsScalarTower k F E] [NeZero (2:F)] [NeZero (2:E)] [Algebra F (Alg k)] [Algebra E (Alg k)] [IsScalarTower F E (Alg k)] in
private theorem supportRowTrace_count (I : Ideal (Poly F n)) (rows : List (row)) :
    supportRowTrace (fun G ↦ value G) I rows = polynomialRowsProjectedCount j P Q ψ I rows := by
  induction rows generalizing I with
  | nil => rfl
  | cons r t h => rcases r with ⟨G,b⟩; exact congrArg ((if b then value I - value (I⊔G) else 0) + ·) (h (I⊔G))

include σ τ qE hp in
theorem polynomialSupportTree_extensionTrace
    (rows : List (Ideal (Poly F n) × Bool)) (I : Ideal (Poly F n)) [Nontrivial (chartRing I)]
    (f : (X I) ⟶ Spec (.of F)) (base : f = π I) (J : CompactificationOf (Over.mk f)) :
    alternatingRootPowers n (d+1) (fun i ↦ cp ((tower I) ⋙ (selector I rows)) f J i) =
      polynomialRowsProjectedCount j P Q ψ I rows := by
  rw [← supportRowTrace_count]
  apply polynomialSupportTree_powerTrace P Q ι ψ odd p q card hp (d+1)
  · intro G sub
    have em : ¬ Nontrivial (chartRing G) := not_nontrivial_iff_subsingleton.mpr sub
    rw [polynomialProjectedCount_allPowers G P Q σ τ j p q card d qE hp (emb) ψ]
    simp only [polynomialUnitSpectrum,dite_eq_right em,Multiset.map_zero,Multiset.sum_zero,mul_zero,Finset.sum_const_zero]
  · intro G non structural fac C
    subst structural
    have eq (i : ℕ) : (cp (tower G) (π G) C i) = num G i := by
      obtain ⟨fin,he⟩ := polynomialUnitSpectrum_stacks (Ω:=Alg F) G P Q C p q card hp ι ψ i
      exact (compactFrobeniusRoots_eq ι ψ _ (fin:=fin)).trans he.symm
    simp_rw [eq]
    exact (polynomialProjectedCount_allPowers G P Q σ τ j p q card d qE hp (emb) ψ).symm
  · exact base

end DimensionGrowth.Deligne
