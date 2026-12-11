/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedGeometricCharacter
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityTorsionCoefficientDiagram
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverRestriction

/-! The rank obligation at a closed phase fibre is an equality between two
geometric compact ranks on that fibre. The field of definition and the
arithmetic Frobenius are absent from this equality. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "S" => A.domain t
local notation "B" => fourierComponentRing (S)

/-- The additive character and quadratic sign are imposed on the compact
cohomology of the actual simultaneous geometric root cover. -/
def geometricDeckRank (M : ConstructiblePhaseModel (k := k) (S) (A.value t))
    (U : ConstructiblePhaseModel (k := k) (S) (A.unit t))
    (K : CompactificationOf (Over.mk (Spec.algebraMap Ω (B))))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) : ℕ :=
  Module.finrank ℂ (characterTwist
    (complexDeckRepresentation M.phase U.phase K Ω 2 (i : ℤ) (ι.comp (algebraMap ℚ_[2] Coeff)))
    (arithmeticDeckCharacter ψ)).invariants

section ClosedPoint
variable {E : Type} [Field E] [Fintype E] [Algebra k E] (j : E →ₐ[k] Alg k) (z : Vec E m)
local notation "x₀" => extendVec j.toRingHom z
local notation "S₀" => A.domain (x₀)

private theorem arithmeticWeights_geometricRank (desc : A.definedOver) (ι : Coeff →+* ℂ)
    (odd : ringChar k ≠ 2) (size : ∃ b, A.bounded b) (pt : (S₀).Nonempty)
    (closed : zeroLocus Ω (vanishingIdeal Ω (S₀)) = (S₀)) (ψ : AddChar k ℂ) (i : ℕ)
    (M : ConstructiblePhaseModel (k := k) (S₀) (A.value (x₀)))
    (U : ConstructiblePhaseModel (k := k) (S₀) (A.unit (x₀)))
    (K : CompactificationOf (Over.mk (Spec.algebraMap Ω (fourierComponentRing (S₀))))) :
    (arithmeticFibreWeights j A desc z ι odd size pt closed ψ i).card = geometricDeckRank A (x₀) M U K ι ψ i := by
  let p := ringChar E
  have : CharP E p := ringChar.charP E
  have card := FiniteField.card E p
  have : Fact p.Prime := ⟨card.choose_spec.1⟩
  have hp : 2 ≠ p := by
    change 2 ≠ ringChar E
    rw [← Algebra.ringChar_eq k E]
    exact odd.symm
  let C := (residueFibrePresentation A (x₀) desc size.choose_spec closed).extendResidue j z A
  rw [arithmeticFibreWeights_card,
    closedArithmeticFibreOperators_eq_presentation j A desc z ι odd size pt closed p card.choose card.choose_spec.2 hp]
  obtain ⟨e⟩ := C.arithmeticSignedSpace_geometric j A desc z ι size.choose_spec pt p card.choose
    card.choose_spec.2 hp ψ i M U K
  exact e.finrank_eq
end ClosedPoint

/-- Weight multiplicity summed over all weights equals the intrinsic
character dimension, for every compactification on the geometric fibre. -/
theorem residueFibreWeights_card_eq_geometricDeckRank (desc : A.definedOver) (ι : Coeff →+* ℂ)
    (odd : ringChar k ≠ 2) (size : ∃ b, A.bounded b) (pt : (S).Nonempty)
    (closed : zeroLocus Ω (vanishingIdeal Ω (S)) = (S)) (ψ : AddChar k ℂ) (i : ℕ)
    (M : ConstructiblePhaseModel (k := k) (S) (A.value t))
    (U : ConstructiblePhaseModel (k := k) (S) (A.unit t))
    (K : CompactificationOf (Over.mk (Spec.algebraMap Ω (B)))) :
    (residueFibreWeights A desc ι odd size ψ i t pt closed).card = geometricDeckRank A t M U K ι ψ i :=
  arithmeticWeights_geometricRank A (parameterResidueField t).val (residueParameter t) desc ι odd size pt closed ψ i M U K

/-- A comparison on any one geometric compactification suffices in every degree. -/
def GeometricCharacterRanksAt (H : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
  ∃ (M : ConstructiblePhaseModel (k := k) (S) (A.value t))
    (U : ConstructiblePhaseModel (k := k) (S) (A.unit t))
    (K : CompactificationOf (Over.mk (Spec.algebraMap Ω (B)))),
    ∀ i, H.rank A ψ t i = geometricDeckRank A t M U K ι ψ i

private def closedPolynomialModel {w : Vec Ω n → Ω} (pt : (S).Nonempty)
    (closed : zeroLocus Ω (vanishingIdeal Ω (S)) = (S))
    (p : Poly Ω n) (hp : ∀ x ∈ (S), eval x p = w x) : ConstructiblePhaseModel (k := k) (S) w where
  inhabitedDomain := pt
  locus := Set.univ
  constructible := .univ
  membership x := iff_of_true (Set.mem_univ _) (closed.le x.property)
  phase := Ideal.Quotient.mk _ p
  evaluation_eq x hx := hp x.val hx

/-- On a nonempty closed fibre the new geometric criterion is equivalent
to the previous arithmetic rank equality. Both polynomial models and
a common geometric compactification exist for the converse. -/
theorem geometricCharacterRanksAt_iff_residueRank (H : EtaleData) (desc : A.definedOver) (ι : Coeff →+* ℂ)
    (odd : ringChar k ≠ 2) (size : ∃ b, A.bounded b) (pt : (S).Nonempty)
    (closed : zeroLocus Ω (vanishingIdeal Ω (S)) = (S)) (ψ : AddChar k ℂ) :
    GeometricCharacterRanksAt A t H ι ψ ↔
      ∀ i, H.rank A ψ t i = (residueFibreWeights A desc ι odd size ψ i t pt closed).card := by
  constructor
  · rintro ⟨M,U,K,rank⟩ i
    exact (rank i).trans (residueFibreWeights_card_eq_geometricDeckRank A t desc ι odd size pt closed ψ i M U K).symm
  · intro rank
    let C := residueFibrePresentation A t desc size.choose_spec closed
    let f := (parameterResidueField t).val.toRingHom
    let M := closedPolynomialModel A t pt closed (MvPolynomial.map f C.phase) (fun x hx ↦
      (eval₂_eq_eval_map f x C.phase).symm.trans ((C.values x hx).1))
    let U := closedPolynomialModel A t pt closed (MvPolynomial.map f C.unit) (fun x hx ↦
      (eval₂_eq_eval_map f x C.unit).symm.trans ((C.values x hx).2))
    let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
    let K := EndpointOrthogonality.stacksCompactification (fourierAmbientCoverModel (k := k) (K := Ω) M.phase).base
    exact ⟨M,U,K,fun i ↦ (rank i).trans (residueFibreWeights_card_eq_geometricDeckRank A t desc ι odd size pt closed ψ i M U K)⟩

section Realization
variable (seed : EtaleData) (ι : Coeff →+* ℂ)
local notation "data₀" => withClosedFibreSpectra seed ι
local notation "data₁" => withFinitePhaseSpectra (withAffineFibreSpectra (data₀))
local notation "H" => ((data₁).withBettiGraphRanks ι).withGeometricRanks ι

def RemainingGeometricCharacterRanksAndNonclosedModels : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
    ∀ (_odd : ringChar k ≠ 2) (desc : A.definedOver) (_size : ∃ b, A.bounded b), ψ ≠ 1 →
    ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (j : E →ₐ[k] Alg k) (z : Vec E m) (_ : (A.domain (extendVec j.toRingHom z)).Infinite),
      ¬ UnitAffineFibre A (extendVec j.toRingHom z) →
      let t₀ := extendVec j.toRingHom z
      if zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t₀)) = A.domain t₀ then
        GeometricCharacterRanksAt A t₀ (H) ι ψ
      else Nonempty (PhaseDeckRealization j A desc z ι ψ (H))

theorem traceAndWeights_of_geometricCharacterRanks
    (h : RemainingGeometricCharacterRanksAndNonclosedModels seed ι) : Claim.traceAndWeights (H) := by
  apply traceAndWeights_of_closedRanksAndNonclosedRealizations seed ι
  intro k _ _ m n A ψ odd desc size nt E _ _ _ _ j z inf nonaff
  have hh := h k m n A ψ odd desc size nt E j z inf nonaff
  dsimp only at hh ⊢
  split
  next closed =>
    rw [ite_eq_left closed] at hh
    exact (geometricCharacterRanksAt_iff_residueRank A _ _ desc ι odd size inf.nonempty closed ψ).mp hh
  next nc => simpa only [ite_eq_right nc] using hh

end Realization
end DimensionGrowth.Deligne
