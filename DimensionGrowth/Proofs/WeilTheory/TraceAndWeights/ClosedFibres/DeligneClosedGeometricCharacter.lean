/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueCompactChart
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneNilpotentDeckAction
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedFibreSpectrumPower

/-! The cardinality of the arithmetic signed spectrum is the dimension of
the simultaneous character space on the reduced geometric fibre, with any
compactification of that fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 650000

private def characterSpaceEquiv {k : Type} {V W : Type*} [Field k] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (a : Representation ℂ (PhaseDeck k) V)
    (b : Representation ℂ (PhaseDeck k) W) (ψ : AddChar k ℂ) (e : V ≃ₗ[ℂ] W)
    (he : ∀ t x, e (a t x) = b t (e x)) :
    (characterTwist a (arithmeticDeckCharacter ψ)).invariants ≃ₗ[ℂ]
      (characterTwist b (arithmeticDeckCharacter ψ)).invariants := by
  apply e.ofSubmodules
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv]
  change (∀ g, arithmeticDeckCharacter ψ g • a g (e.symm (e x)) = e.symm (e x)) ↔
    ∀ g, arithmeticDeckCharacter ψ g • b g (e x) = e x
  simp only [e.symm_apply_apply]
  constructor
  · intro h g
    simpa only [map_smul, he] using congrArg e (h g)
  · intro h g
    apply e.injective
    rw [map_smul,he,h g]

section Character
variable {k E Ω R B : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [CommRing R] [Nontrivial R] [Algebra k R] [Algebra E R]
    [Algebra.FiniteType E R] [CommRing B] [Algebra k B] [Algebra Ω B]
    (r s : R) (unit : IsUnit s) (u v : B)
    (K : CompactificationOf (Over.mk (Spec.algebraMap Ω B)))
    (p d : ℕ) [Fact p.Prime] [CharP E p] (q : Fintype.card E = p^d) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) (σ : Alg E ≃ₐ[E] Ω) (i : ℕ) (ψ : AddChar k ℂ)
local notation "D" => affineUnitDeckOperators k E r s unit p d q hp ι
local notation "J" => (unitDeckCover_arithmeticModels k E r s unit).choose
local notation "extC" => ModuleCat.extendScalars.{0,0,1} ι

variable [NeZero (2:E)]
include σ in
private theorem affineUnit_signedSpaceComparison
    (e : rationalDeckModule k r s (J) Ω 2 (i : ℤ) ≅ rationalDeckModule k u v K Ω 2 (i : ℤ))
    (h : ∀ g : PhaseDeck k, (arithmeticDeckRationalAction r s (J) Ω 2 (i : ℤ) g).asHom ≫ e.hom =
      e.hom ≫ (arithmeticDeckRationalAction u v K Ω 2 (i : ℤ) g).asHom) :
    Nonempty ((D).signedSpace ψ i ≃ₗ[ℂ]
      (characterTwist (complexDeckRepresentation u v K Ω 2 (i : ℤ) ι) (arithmeticDeckCharacter ψ)).invariants) := by
  obtain ⟨a,ha,_⟩ := affineUnitDeckOperators_coordinates k E r s unit p d q hp ι σ i
  let c := a.symm.trans ((extC).mapIso e).toLinearEquiv
  refine ⟨characterSpaceEquiv ((D).action i) _ ψ c (fun g y ↦ ?_)⟩
  obtain ⟨x,rfl⟩ := a.surjective y
  change (extC).map e.hom (a.symm ((D).action i g (a x))) =
    (extC).map (arithmeticDeckRationalAction u v K Ω 2 (i : ℤ) g).asHom ((extC).map e.hom (a.symm (a x)))
  rw [← ha, a.symm_apply_apply, a.symm_apply_apply]
  exact ConcreteCategory.congr_hom (((extC).map_comp _ _).symm.trans
    ((congrArg (extC).map (h g)).trans ((extC).map_comp _ _))) x

end Character

section Presentation
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    {m n : ℕ} (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
    (ι : Coeff →+* ℂ) (C : ClosedFibrePresentation j A z)
local notation "Ω" => Alg k
local notation "t" => extendVec j.toRingHom z
local notation "S" => A.domain (t)
local notation "V" => vanishingIdeal Ω (S)
local notation "B" => fourierComponentRing (S)
local notation "φ" => MvPolynomial.map (σ := Fin n) j.toRingHom
local notation "π" => Ideal.Quotient.mk C.equations
local notation "ι₂" => ι.comp (algebraMap ℚ_[2] Coeff)

/-- The character spaces are linearly isomorphic, including their
multiplicities when several eigenvalues have the same weight. -/
theorem ClosedFibrePresentation.arithmeticSignedSpace_geometric
    {b : ℕ} (bound : A.bounded b) (pt : (S).Nonempty) (p d : ℕ) [Fact p.Prime] [CharP E p]
    (q : Fintype.card E = p^d) (hp : 2 ≠ p) (ψ : AddChar k ℂ) (i : ℕ)
    (M : ConstructiblePhaseModel (k := k) (S) (A.value (t)))
    (U : ConstructiblePhaseModel (k := k) (S) (A.unit (t)))
    (K : CompactificationOf (Over.mk (Spec.algebraMap Ω (B)))) :
    Nonempty ((C.arithmeticOperators j A desc z ι bound pt p d q hp).operators.signedSpace ψ i ≃ₗ[ℂ]
      (characterTwist (complexDeckRepresentation M.phase U.phase K Ω 2 (i : ℤ) (ι₂))
        (arithmeticDeckCharacter ψ)).invariants) := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ (j.commutes x).symm)
  have : IsAlgClosure E Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) E⟩
  have : NeZero (2:E) := ⟨Ring.two_ne_zero ((ringChar.eq E p) ▸ hp.symm)⟩
  have data := closedFibre_unitData j A z C.equations C.phase C.unit bound pt C.locus C.values
  have := data.1
  let incl := Spec.map (CommRingCat.ofHom C.geometricReduction.toRingHom)
  let baseIdeal := C.equations.map (φ)
  have : IsClosedImmersion incl := IsClosedImmersion.spec_of_surjective _
    (Ideal.Quotient.factor_surjective (baseIdeal.le_radical.trans_eq C.geometricEquations_radical))
  have : Surjective incl := ((universalHomeomorphism_iff_integral_universallyInjective_surjective incl).mp
    C.geometricReduction_universalHomeomorphism).2.2
  let J := (unitDeckCover_arithmeticModels k E ((π) C.phase) ((π) C.unit) data.2).choose
  have vals := C.geometricReduction_functions M U
  obtain ⟨e,act⟩ := polynomialDeck_reducedCompactComparison (k := k) C.equations (V) C.phase C.unit
    C.geometricReduction M.phase U.phase vals.1 vals.2 J K 2 (i : ℤ)
  exact affineUnit_signedSpaceComparison ((π) C.phase) ((π) C.unit) data.2 M.phase U.phase K
    p d q hp (ι₂) (IsAlgClosure.equiv E (Alg E) Ω) i ψ e act

end Presentation
end DimensionGrowth.Deligne
