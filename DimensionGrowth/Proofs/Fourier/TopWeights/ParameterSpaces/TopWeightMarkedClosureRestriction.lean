/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSupportedBoundarySelector
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticMarkedTower
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalQuotientStep

/-! Frobenius on a selected tower may be computed on a closed chart
containing its support, with the compactification induced from the ambient
one. The first arithmetic graph ideal gives this chart on the marked open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

section
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X Z : Scheme.{0}} (f : X ⟶ Spec (.of E)) [QuasiCompact f] (J : CompactificationOf (Over.mk f))
    (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q) (O : X.Opens)
    (z : Z ⟶ X) [IsClosedImmersion z] (comp : Set.range O.ι.base = (Set.range z.base)ᶜ)
    (D : ℕᵒᵖ ⥤ ModSheaf X (Integral k)) (D' : ℕᵒᵖ ⥤ ModSheaf Z (Integral k))
    (c : D ⋙ arithmeticPullback z (ModuleCat.{0} (Integral k)) ≅ D')
local notation "Λ" => Integral k
local notation "up" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "Fr" g:arg L:arg i:arg => compactSupportSheafFrobenius (Λ) g L (Alg E) p q card i

include c comp in
/-- The whole compact spectrum in each degree is preserved, before
applying any weight filter or any alternating-trace operation. -/
theorem supportedClosedChart_roots (T : OpenClosedCut X) (outside : ∀ x ∈ T.support, x ∉ O) (i : ℤ) :
    compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((D ⋙ T.selector (Λ)) ⋙ (up X)) (Fr f J i)) =
      compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((D' ⋙ (T.pull z).selector (Λ)) ⋙ (up Z))
        (Fr (z ≫ f) (J.restrictClosed z) i)) :=
  (roots_towerIso ι ψ (Ω:=Alg E) f J p q card
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (T.supportedBoundaryIso (R:=Λ) O outside)) (up X)) i).trans
    (roots_closedSubtree ι ψ (Ω:=Alg E) f J p q card O z comp D D' c T i)
end

variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {m : ℕ} (S : Set (Vec Ω m)) (w : Fin m)
local notation "I₀" => supportEquationIdeal E S
local notation "φ" => Ideal.Quotient.mk (I₀)
local notation "z" => Spec.map (CommRingCat.ofHom (principalChartMap (φ) (X w) ((φ) (X w)) rfl))
local notation "O" => (markedChartOpen E w) ⁻¹ᵁ supportExterior E S
local notation "q₀" => Spec.map (CommRingCat.ofHom (φ))

theorem markedGraphIdeal_closed : IsClosedImmersion (z) :=
  MorphismProperty.of_isPullback (principalChartMap_isPullback (φ) (X w) ((φ) (X w)) rfl).flip
    (IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective)

/-- The complement of the first open of the canonical tree is the
range of the localized arithmetic quotient, on all scheme points. -/
theorem markedGraphIdeal_complement : Set.range (O).ι.base = (Set.range (z).base)ᶜ := by
  let sq := principalChartMap_isPullback (φ) (X w) ((φ) (X w)) rfl
  have van : Set.range (q₀).base = PrimeSpectrum.zeroLocus ((I₀) : Set (Poly E m)) := by
    change Set.range (PrimeSpectrum.comap (φ)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
  rw [Scheme.Opens.range_ι]
  ext x
  change (¬ (markedChartOpen E w) x ∈ PrimeSpectrum.zeroLocus ((I₀) : Set (Poly E m))) ↔ ¬ x ∈ Set.range (z)
  rw [←van]
  apply not_congr
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨l,hx,_⟩ := Scheme.exists_preimage_of_isPullback sq x y hy.symm
    exact ⟨l,hx⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(congrArg (fun f : Spec (.of (Localization.Away ((φ) (X w)))) ⟶ Spec (.of (Poly E m)) ↦ f y) sq.w).symm⟩

theorem markedGraphIdeal_structure :
    (z) ≫ markedChartStructure E w =
      Spec.algebraMap E (Localization.Away ((φ) (X w))) := by
  rw [markedChartStructure,←Category.assoc,(principalChartMap_isPullback (φ) (X w) ((φ) (X w)) rfl).w]
  simp only [Spec.algebraMap,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))

theorem canonicalMarkedCut_offExterior (d : ℕ) :
    ∀ x ∈ ((canonicalSupportCut E S (d+1)).pull (markedChartOpen E w)).support, x ∉ (O) := by
  intro x hx h
  exact hx.elim (fun v ↦ v.2) (fun v ↦ v.1 h)

end DimensionGrowth.Deligne
