/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneCoverTraceCompactification
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckCoverWeightSource
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportCompactificationIndependence
import TauCeti.RingTheory.KrullDimension.Integral

/-! A single arithmetic permutation system gives every translated
fixed-point trace on a finite-type affine unit chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false



variable (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [NeZero (2:E)]
    {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] [Algebra E R] [Algebra.FiniteType E R]
    (r s : R) (unit : IsUnit s)
local notation "A₀" => deckPairRing k r s
local notation "B₀" => unitDeckSite k r s
local notation "X₀" => unitDeckSource k r s
local notation "Y₀" => unitDeckTarget k r s
local notation "π₀" => unitDeckProjection k r s
local notation "f₀" => Spec.algebraMap E R
local notation "f₁" => Spec.algebraMap E (A₀)

/-- Actual arithmetic cohomology of the given two-root cover on the base
compactification of a simultaneous finite model. -/
def affineUnitDeckOperators (p e : ℕ) [Fact p.Prime] [CharP E p]
    (card : Fintype.card E = p^e) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ) : PhaseDeckOperators k := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing E R
  have two : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : E))).map (algebraMap E R)
  obtain ⟨fin,et⟩ := unitDeckCover_finiteEtale k r s unit two
  let : IsFinite ((B₀).inclusion.map (π₀)) := fin
  let : Etale ((B₀).inclusion.map (π₀)) := et
  let : IsNoetherian (Y₀).obj := isNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian ((B₀).inclusion.obj (Y₀)) := inferInstanceAs (IsLocallyNoetherian (Y₀).obj)
  have : IsLocallyNoetherian (X₀).obj := LocallyOfFiniteType.isLocallyNoetherian ((B₀).inclusion.map (π₀))
  let : IsNoetherian (X₀).obj := { toCompactSpace := inferInstanceAs (CompactSpace (Spec (.of (A₀)))) }
  let : LocallyOfFiniteType (f₀) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact unitDeckOperators (k := k) r s (unitDeckCover_arithmeticModels k E r s unit).choose p e card hp ι

variable [IsScalarTower k E R] (j : E →ₐ[k] Alg k)

/-- The Frobenius, weight sources and all deck translations belong to one
system of operators on the original cover. -/
theorem unitChart_allTranslatedTraces (p e : ℕ) [Fact p.Prime] [CharP E p]
    (card : Fintype.card E = p^e) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ) :
    let model := affineUnitDeckOperators k E r s unit p e card hp ι
    (∀ i z, (model.frobenius i).charpoly.IsRoot z → CompactWeightSource E ι i z) ∧
    (∀ (ψ : AddChar k ℂ) i z, z ∈ model.signedSpectrum ψ i →
      ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ z ∧ ‖z‖ = (Fintype.card E : ℝ)^((w : ℝ)/2)) ∧
    ∀ (g : PhaseDeck k) (D : DeckTwistCoordinates j (phaseDeckCoordinates k g)) (d : ℕ),
      ringKrullDim R ≤ d →
      (Nat.card (Σ x : R →ₐ[E] E, {y : E // y^Fintype.card k-y = x r-D.offset} ×
        {w : E // D.scale*w^2 = x s}) : ℂ) =
        ∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (model.action i g ∘ₗ model.frobenius i) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing E R
  have two : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : E))).map (algebraMap E R)
  obtain ⟨fin,et⟩ := unitDeckCover_finiteEtale k r s unit two
  let : IsFinite ((B₀).inclusion.map (π₀)) := fin
  let : Etale ((B₀).inclusion.map (π₀)) := et
  let : IsNoetherian (Y₀).obj := isNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian ((B₀).inclusion.obj (Y₀)) := inferInstanceAs (IsLocallyNoetherian (Y₀).obj)
  have : IsLocallyNoetherian (X₀).obj := LocallyOfFiniteType.isLocallyNoetherian ((B₀).inclusion.map (π₀))
  let : IsNoetherian (X₀).obj := { toCompactSpace := inferInstanceAs (CompactSpace (Spec (.of (A₀)))) }
  let : LocallyOfFiniteType (f₀) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have comp : ((B₀).inclusion.map (π₀)) ≫ (f₀) = (f₁) := by
    change (Spec.algebraMap R (A₀)) ≫ (f₀) = (f₁)
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  have : LocallyOfFiniteType (f₁) := comp ▸ inferInstanceAs (LocallyOfFiniteType (((B₀).inclusion.map (π₀)) ≫ (f₀)))
  let jY := (unitDeckCover_arithmeticModels k E r s unit).choose
  obtain ⟨jX,b,fb,base,sq⟩ := (unitDeckCover_arithmeticModels k E r s unit).choose_spec
  let D := unitDeckOperators (k := k) r s jY p e card hp ι
  refine ⟨?_,unitDeckOperators_signedWeight (k := k) r s jY p e card hp ι,?_⟩
  · intro i z root
    change (D.frobenius i).charpoly.IsRoot z at root
    rw [unitDeckOperators_charpoly] at root
    exact coverPermutationSystem_weightSource (π₀) (f₁) jX (f₀) jY b base sq p e card hp ι i z root
  · intro g coordinates d dim
    let a := r-algebraMap E R coordinates.offset
    let b := algebraMap E R coordinates.scale⁻¹*s
    have hb : IsUnit b := ((isUnit_iff_ne_zero.mpr (inv_ne_zero (coordinates.scale_ne j (phaseDeckCoordinates k g)))).map (algebraMap E R)).mul unit
    rw [← Nat.card_congr (affineDeckTwistPointsEquiv j (phaseDeckCoordinates k g) coordinates r s)]
    have count := unitCoverTrace_pointCount k E a b hb jY p e card hp ι d dim
    refine count.trans (Finset.sum_congr rfl ?_)
    intro i _
    apply congrArg ((-1 : ℂ)^i * ·)
    change _ = LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i)
    rw [unitDeckOperators_translatedTrace]
    exact congrArg ι (arithmeticCoverTrace_twist r s jY 2 p e card j g coordinates i)

end DimensionGrowth.Deligne
