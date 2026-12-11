/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactChartReduction
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitChartCoordinates

/-! The compact permutation module of the polynomial chart over the field of
definition, compared equivariantly with the reduced geometric fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticHalving
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 650000

/-- The rational compact cohomology of the simultaneous root cover, expressed on the base. -/
abbrev rationalDeckModule (k : Type) [Fintype k] {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (r s : R) (J : CompactificationOf (Over.mk (Spec.algebraMap F R)))
    (Ω : Type) [Field Ω] [Algebra F Ω] (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :=
  (rationalLim.{1} (ℓ := ℓ)).obj ((EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]) ⋙
    (locallyConstantCoefficient ℤ_[ℓ] (Spec (.of (deckPairRing k r s))) ⋙
      etaleModuleDirectImage.{0,0} ℤ_[ℓ] (Spec.algebraMap R (deckPairRing k r s))) ⋙
    compactSupportSheafCohomology ℤ_[ℓ] (Spec.algebraMap F R) J Ω i)

private theorem compose_deck_square {C : Type*} [Category* C] {A B T : C} {x : A ⟶ A}
    {y : B ⟶ B} {z : T ⟶ T} {h : A ⟶ B} {j : B ⟶ T}
    (one : x ≫ h = h ≫ y) (two : y ≫ j = j ≫ z) :
    x ≫ (h ≫ j) = (h ≫ j) ≫ z := by rw [reassoc_of% one,two,Category.assoc]

section Polynomial
variable {k E Ω : Type} [Field k] [Fintype k] [Field E] [Field Ω]
    [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] {n : ℕ}
    (I : Ideal (Poly E n)) (V : Ideal (Poly Ω n)) (P Q : Poly E n)
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap E Ω)
local notation "W" => I.map (φ)
local notation "R₀" => Poly E n ⧸ I
local notation "R₁" => Poly Ω n ⧸ (W)
local notation "B" => Poly Ω n ⧸ V
local notation "π₀" => Ideal.Quotient.mk I
local notation "π₁" => Ideal.Quotient.mk (W)
local notation "e₀" => polynomialChartScalarExtension (E := Ω) I
local notation "b₀" => baseChartRingMap (e₀)
/-- For any compactifications on the two charts, a single rational linear
isomorphism carries every deck operator from the finite-field chart to its
geometric reduction. -/
theorem polynomialDeck_reducedCompactComparison
    (ρ : (R₁) →ₐ[Ω] (B)) (u v : B) (hP : ρ ((π₁) ((φ) P)) = u) (hQ : ρ ((π₁) ((φ) Q)) = v)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom ρ.toRingHom))]
    [Surjective (Spec.map (CommRingCat.ofHom ρ.toRingHom))]
    (J : CompactificationOf (Over.mk (Spec.algebraMap E (R₀))))
    (K : CompactificationOf (Over.mk (Spec.algebraMap Ω (B))))
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :
    ∃ e : rationalDeckModule k ((π₀) P) ((π₀) Q) J Ω ℓ i ≅ rationalDeckModule k u v K Ω ℓ i,
      ∀ g : PhaseDeck k, (arithmeticDeckRationalAction ((π₀) P) ((π₀) Q) J Ω ℓ i g).asHom ≫ e.hom =
        e.hom ≫ (arithmeticDeckRationalAction u v K Ω ℓ i g).asHom := by
  let incl := Spec.map (CommRingCat.ofHom ρ.toRingHom)
  let f := ρ.toRingHom.comp (b₀)
  have old (p : Poly E n) : f ((π₀) p) = ρ ((π₁) ((φ) p)) :=
    congrArg ρ (polynomialChartScalarExtension_class I p)
  have scalars (a : k) : f (algebraMap k (R₀) a) = algebraMap k (B) a := by
    change ρ (baseChartRingMap (e₀) (algebraMap k (R₀) a)) = _
    rw [IsScalarTower.algebraMap_apply k E (R₀), baseChartRingMap_algebraMap,
      ← IsScalarTower.algebraMap_apply k E Ω, ρ.commutes, ← IsScalarTower.algebraMap_apply k Ω (B)]
  let g := Spec.map (CommRingCat.ofHom (b₀))
  have fac : incl ≫ g = Spec.map (CommRingCat.ofHom f) := by rw [← Spec.map_comp]; rfl
  have base : incl ≫ Spec.algebraMap Ω (R₁) = Spec.algebraMap Ω (B) := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ρ.commutes))
  obtain ⟨K₀,iso⟩ := compactSheafIso_afterReduction (Spec.algebraMap E (R₀)) J g (Spec.algebraMap Ω (R₁))
    (AffineEtaleStalk.etaleChartBasePullback (e₀)) incl _ base
  have c := (iso ℤ_[ℓ] i).some
  rw [fac] at c
  obtain ⟨e,act⟩ := deckRationalComparisonOfCompactPullback f ((π₀) P) ((π₀) Q) u v
    ((old P).trans hP) ((old Q).trans hQ) scalars J K₀ ℓ i c
  have : LocallyOfFiniteType (Spec.algebraMap Ω (B)) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  let h := deckCompactificationRationalIso (k := k) u v K₀ K Ω ℓ i
  exact ⟨e ≪≫ h,fun g ↦ compose_deck_square (act g) (deckCompactificationRationalIso_deck u v K₀ K Ω ℓ i g)⟩

end Polynomial
end DimensionGrowth.Deligne
