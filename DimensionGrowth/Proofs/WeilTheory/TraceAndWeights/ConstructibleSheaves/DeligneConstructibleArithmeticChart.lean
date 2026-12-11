/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleAffineCharacter
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedGeometricCharacter
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedGeometricCharacter

/-! Any finite-type arithmetic affine chart with a specified scalar extension
computes the geometric character space in each degree, on any compactification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier EllipticHalving BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {k E Ω A B : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Field Ω]
    [Algebra k E] [Algebra E Ω] [CommRing A] [Nontrivial A] [Algebra k A] [Algebra E A]
    [Algebra.FiniteType E A] [CommRing B] [Algebra k B] [Algebra Ω B] [Algebra.FiniteType Ω B]
    (e : Ω ⊗[E] A ≃ₐ[Ω] B) (r s : A) (unit : IsUnit s) (u v : B)
    (J : CompactificationOf (Over.mk (Spec.algebraMap Ω B)))
    (p d : ℕ) [Fact p.Prime] [CharP E p] (q : Fintype.card E = p^d) (hp : 2 ≠ p)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (σ : Alg E ≃ₐ[E] Ω)
variable [NeZero (2:E)]
local notation "φ" => baseChartRingMap e
local notation "D" => affineUnitDeckOperators k E r s unit p d q hp (ι.comp (algebraMap ℚ_[2] Coeff))

include σ in
/-- The finite-field operator and the compact projector on the full geometric
base change have the same multiplicity in every degree. -/
theorem affineSignedSpectrum_card_of_baseChange (scalars : ∀ c : k, (φ) (algebraMap k A c) = algebraMap k B c)
    (rEq : (φ) r = u) (sEq : (φ) s = v) (i : ℕ) :
    ((D).signedSpectrum ψ i).card = Module.finrank (characterCoefficientField ι ψ)
      (arithmeticCharacterFieldSpace ι ψ u v J (i : ℤ)) := by
  have : Surjective (𝟙 (Spec (.of B))) := ⟨fun x ↦ ⟨x,rfl⟩⟩
  let J₀ := (unitDeckCover_arithmeticModels k E r s unit).choose
  let f := Spec.algebraMap E A
  let w := Spec.algebraMap Ω B
  let b := Spec.map (CommRingCat.ofHom (φ))
  obtain ⟨K,c⟩ := compactSheafIso_afterReduction f J₀ b w (AffineEtaleStalk.etaleChartBasePullback e)
    (𝟙 (Spec (.of B))) w (Category.id_comp _)
  have comp := (c ℤ_[2] (i : ℤ)).some
  rw [Category.id_comp] at comp
  obtain ⟨a,ha⟩ := deckRationalComparisonOfCompactPullback (φ) r s u v rEq sEq scalars J₀ K 2 (i : ℤ) comp
  have : LocallyOfFiniteType w := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let h := deckCompactificationRationalIso (k := k) u v K J Ω 2 (i : ℤ)
  have axes (g : PhaseDeck k) := deckCompactificationRationalIso_deck u v K J Ω 2 (i : ℤ) g
  have ge := affineUnit_signedSpaceComparison r s unit u v J p d q hp (ι.comp (algebraMap ℚ_[2] Coeff)) σ i ψ
    (a ≪≫ h) (fun g ↦ by rw [Iso.trans_hom, ← Category.assoc,ha,Category.assoc,axes];rfl)
  exact ((D).signedSpectrum_card ψ i).trans (ge.some.finrank_eq.trans (arithmeticCharacterFieldSpace_finrank ι ψ u v J _))

end DimensionGrowth.Deligne
