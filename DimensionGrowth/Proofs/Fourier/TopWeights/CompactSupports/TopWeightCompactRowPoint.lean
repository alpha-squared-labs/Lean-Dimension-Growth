/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactDirectImageWeights
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckCompactificationTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LerayPointComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LerayFrobeniusComparisonDischarge

/-! Frobenius on the compact direct image over a finite field, computed in the
specified compactification. Naturality on all dyadic torsion sheaves retains
both coefficient operators and changes of precision. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {E Ω : Type} [Field E] [Fintype E] [Field Ω] [IsAlgClosed Ω] [Algebra E Ω]
    {X : Scheme.{0}} [IsNoetherian X] (f : X ⟶ Spec (.of E)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] (J : CompactificationOf (Over.mk f))
    (p a : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^a)
local notation "U" => (IsLPowerTorsion 2 X).ι
local notation "P" => Spec (.of E)
local notation "J₀" => CompactificationOf.ofProper (𝟙 (P))
local notation "H₀" => compactSupportSheafCohomology ℤ_[2] (𝟙 (P)) (J₀) Ω 0
local notation "φ₀" => compactSupportSheafFrobenius ℤ_[2] (𝟙 (P)) (J₀) Ω p a card 0
local notation "R" i:arg => lowerShriekHomology ℤ_[2] f J (i:ℤ)
local notation "H" L:arg i:arg => compactSupportSheafCohomology ℤ_[2] f L Ω (i:ℤ)
local notation "φ" L:arg i:arg => compactSupportSheafFrobenius ℤ_[2] f L Ω p a card (i:ℤ)
local notation "w" => Functor.whiskerLeft

/-- Degree zero at the base point computes every relative compact row and
intertwines its Frobenius with the geometric Frobenius of the original fibre. -/
theorem dyadicCompactRowPoint (i : ℕ) :
    ∃ e : (U) ⋙ (R i) ⋙ (H₀) ≅ (U) ⋙ (H J i),
      w (U) (w (R i) (φ₀)) ≫ e.hom = e.hom ≫ w (U) (φ J i) := by
  let B := BigEtaleSite.containing X
  let X' := B.obj X (BigEtaleSite.contains_containing X)
  let Y := B.obj (P) (B.contains_spec_of_mk_lt _ ((Cardinal.lt_aleph0_of_finite E).trans B.aleph0_lt_cutoff))
  let g : X' ⟶ Y := ObjectProperty.homMk f
  have : IsNoetherian X'.obj := ‹IsNoetherian X›
  have : IsNoetherian Y.obj := inferInstanceAs (IsNoetherian (P))
  have : LocallyOfFiniteType (B.inclusion.map g) := ‹LocallyOfFiniteType f›
  have : QuasiCompact (B.inclusion.map g) := ‹QuasiCompact f›
  have : IsSeparated (B.inclusion.map g) := ‹IsSeparated f›
  have dim : topologicalKrullDim Y.obj ≤ 0 := by
    change topologicalKrullDim (PrimeSpectrum E) ≤ 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,ringKrullDim_eq_zero_of_field]
  have raw := LAdicSheaf.exists_lowerShriekHomology_compactSupportSheafCohomology_iso B 2 g J
    (𝟙 (P)) (J₀) Ω p a card dim (LAdicSheaf.lerayFrobeniusComparison B 2 g J (𝟙 (P)) (J₀) Ω p a card)
  let compared (h : X ⟶ (P)) := ∃ L : CompactificationOf (Over.mk h), ∀ j : ℕ,
      ∃ e : (U) ⋙ (R j) ⋙ (H₀) ≅ (U) ⋙ compactSupportSheafCohomology ℤ_[2] h L Ω (j:ℤ),
        w (U) (w (R j) (φ₀)) ≫ e.hom = e.hom ≫ w (U) (compactSupportSheafFrobenius ℤ_[2] h L Ω p a card j)
  change compared (f ≫ 𝟙 (P)) at raw
  rw [Category.comp_id] at raw
  obtain ⟨L,allRows⟩ := raw
  obtain ⟨e,comm⟩ := allRows i
  let n (G : (IsLPowerTorsion 2 X).FullSubcategory) := 2^G.property.choose
  have pos (G) : 0 < n G := pow_pos (by decide) _
  have ann (G) : n G • 𝟙 G.obj = 0 := G.property.choose_spec
  let c : (U) ⋙ (H L i) ≅ (U) ⋙ (H J i) := NatIso.ofComponents
    (fun G ↦ compactSupportSheafCohomologyCompactificationIso ℤ_[2] f Ω L J G.obj _ (pos G) (ann G) i)
    (fun {G G'} h ↦ compactSupportSheafCohomologyCompactificationIso_hom_naturality ℤ_[2] f Ω L J
      h.hom _ (pos G) (ann G) _ (pos G') (ann G') i)
  refine ⟨e ≪≫ c, NatTrans.ext (funext fun G ↦ ?_)⟩
  exact comm_comp_of_comm (NatTrans.congr_app comm G)
    (compactSupportSheafCohomologyCompactificationIso_hom_frobenius ℤ_[2] f Ω L J p a card
      G.obj _ (pos G) (ann G) i)

end DimensionGrowth.Deligne
