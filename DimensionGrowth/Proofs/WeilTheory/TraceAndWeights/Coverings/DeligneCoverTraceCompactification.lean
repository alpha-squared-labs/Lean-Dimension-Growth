/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DelignePermutationDeckTrace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckCoverWeightSource
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportCompactificationIndependence
import TauCeti.RingTheory.KrullDimension.Integral

/-! The unit cover can be counted with cover-function Frobenius on any
arithmetic compactification of the base, including one chosen for a
different translation. -/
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

include unit in
theorem unitCoverTrace_pointCount (J : CompactificationOf (Over.mk (Spec.algebraMap E R))) (p e : ℕ) [Fact p.Prime] [CharP E p]
    (card : Fintype.card E = p^e) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)
    (d : ℕ) (dim : ringKrullDim R ≤ d) :
    (Nat.card ((A₀) →ₐ[E] E) : ℂ) = ∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i *
      ι (arithmeticCoverTrace (k := k) r s J 2 p e card i) := by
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
  obtain ⟨jY,jX,b,fb,base,sq⟩ := unitDeckCover_arithmeticModels k E r s unit
  have : Module.Finite R (A₀) := deckPairRing_finite k r s
  have dimX : topologicalKrullDim (X₀).obj ≤ d :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (A₀)).le.trans
      ((TauCeti.ringKrullDim_le_of_isIntegral (R := R) (S := A₀)).trans dim)
  rw [← Nat.card_congr (affineRationalSections E (A₀))]
  rw [coverPermutationSystem_pointCount (π₀) (f₁) jX (f₀) jY b base sq p e card hp ι d dimX]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg ((-1 : ℂ)^i * ·)
  rw [← unitCoverPolynomial_sum (k := k) r s J p e card hp ι (i : ℤ)]
  let F := coverPermutationSystem (π₀)
  let := arithmeticCompact_finite (B₀) (Y₀) (f₀) jY p e card hp F (i : ℤ)
  let := arithmeticCompact_finite (B₀) (Y₀) (f₀) J p e card hp F (i : ℤ)
  have eq := LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_compactification
    (B₀) 2 (f₀) (Alg E) p e card jY J F (i : ℤ)
  exact congrArg (fun q : Polynomial ℚ_[2] ↦ (q.map ι).roots.sum) eq

end DimensionGrowth.Deligne
