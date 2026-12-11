/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckPermutationWeights

/-! The finite étale projection on the unit chart as a morphism of the
bounded site used in the arithmetic trace and weight theorems. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] {R : Type} [CommRing R] (r s : R)
local notation "Y₀" => Spec (.of R)
local notation "A" => deckPairRing k r s
local notation "X₀" => Spec (.of (A))

abbrev unitDeckSite := BigEtaleSite.ofSet ({X₀,Y₀} : Set Scheme.{0})
local notation "B" => unitDeckSite k r s
abbrev unitDeckSource := (B).obj (X₀) (BigEtaleSite.contains_ofSet _ (by simp))
abbrev unitDeckTarget := (B).obj (Y₀) (BigEtaleSite.contains_ofSet _ (by simp))
abbrev unitDeckProjection : unitDeckSource k r s ⟶ unitDeckTarget k r s :=
  ObjectProperty.homMk (Spec.algebraMap R (A))
local notation "X₁" => unitDeckSource k r s
local notation "Y₁" => unitDeckTarget k r s
local notation "π" => unitDeckProjection k r s
variable [Nontrivial R] [Algebra k R] (unit : IsUnit s) (two : IsUnit (2 : R))
    {E : Type} [Field E] [Fintype E] [Algebra E R] [Algebra.FiniteType E R]
local notation "f" => Spec.algebraMap E R
local instance : LocallyOfFiniteType (f) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance [IsNoetherianRing R] : IsNoetherian (Y₁).obj := isNoetherian_Spec.mpr inferInstance
local instance [IsNoetherianRing R] [fin : IsFinite ((B).inclusion.map (π))] : IsNoetherian (X₁).obj := by
  let g := (B).inclusion.map (π)
  have : IsLocallyNoetherian ((B).inclusion.obj (Y₁)) := inferInstanceAs (IsLocallyNoetherian (Y₁).obj)
  have : IsLocallyNoetherian (X₁).obj := LocallyOfFiniteType.isLocallyNoetherian g
  exact { toCompactSpace := inferInstanceAs (CompactSpace (X₀)) }

attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-- The lisse permutation system with local weight bound zero on the
original affine unit chart, at every complex embedding. -/
theorem unitDeckSystem_local (q : ℕ) (ι : ℚ_[2] →+* ℂ) :
    letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing E R
    letI : IsFinite ((B).inclusion.map (π)) := (unitDeckCover_finiteEtale k r s unit two).1
    letI : Etale ((B).inclusion.map (π)) := (unitDeckCover_finiteEtale k r s unit two).2
    let F := coverPermutationSystem (π)
    F.IsLisse ∧ LAdicSheaf.IsPointwiseMixedOfWeightLE (B) (Y₁) 2 (f) F q ι 0 ∧
      LAdicSheaf.IsIotaRealizable (B) (Y₁) 2 (f) F ι := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing E R
  let : IsFinite ((B).inclusion.map (π)) := (unitDeckCover_finiteEtale k r s unit two).1
  let : Etale ((B).inclusion.map (π)) := (unitDeckCover_finiteEtale k r s unit two).2
  exact coverPermutationSystem_local (π) (f) ι q

end DimensionGrowth.Deligne
