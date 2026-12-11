/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckClosureTransport
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneTranslatedUnitChart

/-! Complex coordinates for the arithmetic deck action and Frobenius of the
unit chart over a specified geometric field. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem comp_intertwines {C : Type*} [Category* C] {X Y Z : C}
    {x : X ⟶ X} {y : Y ⟶ Y} {z : Z ⟶ Z} {u : X ⟶ Y} {v : Y ⟶ Z}
    (h : x ≫ u = u ≫ y) (h' : y ≫ v = v ≫ z) : x ≫ (u ≫ v) = (u ≫ v) ≫ z := by
  rw [reassoc_of% h,h',Category.assoc]

private theorem coordinates_intertwine (ι : ℚ_[2] →+* ℂ) {U V : ModuleCat.{1} ℚ_[2]}
    [Module.Finite ℚ_[2] V] (c : U ≅ V) (a : U ⟶ U) (b : V ⟶ V)
    (h : a ≫ c.hom = c.hom ≫ b) (x : (ModuleCat.extendScalars.{0,0,1} ι).obj U) :
    let e := ((ModuleCat.extendScalars.{0,0,1} ι).mapIso c).toLinearEquiv.trans
      (Marmon.complexCoordinatesEquiv ι V).symm
    e ((ModuleCat.extendScalars.{0,0,1} ι).map a x) = complexCompactEnd ι V (.of b) (e x) := by
  let F := ModuleCat.extendScalars.{0,0,1} ι
  let v := Marmon.complexCoordinatesEquiv ι V
  change v.symm (F.map c.hom (F.map a x)) =
    v.symm (F.map b (v (v.symm (F.map c.hom x))))
  rw [v.apply_symm_apply]
  apply congrArg v.symm
  exact ConcreteCategory.congr_hom
    ((F.map_comp a c.hom).symm.trans ((congrArg F.map h).trans (F.map_comp c.hom b))) x

section Unit
variable {k R E : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] (r s : R)
    [Field E] [Fintype E] [Algebra E R]
local notation "B" => unitDeckSite k r s
local notation "X₀" => unitDeckSource k r s
local notation "Y₀" => unitDeckTarget k r s
local notation "π" => unitDeckProjection k r s
local notation "f" => Spec.algebraMap E R
variable [AlgebraicGeometry.IsNoetherian (unitDeckSource k r s).obj] [AlgebraicGeometry.IsNoetherian (unitDeckTarget k r s).obj]
    [IsFinite ((unitDeckSite k r s).inclusion.map (unitDeckProjection k r s))]
    [Etale ((unitDeckSite k r s).inclusion.map (unitDeckProjection k r s))]
    [LocallyOfFiniteType (Spec.algebraMap E R)] (j : CompactificationOf (Over.mk (Spec.algebraMap E R)))
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ)
local notation "F" => coverPermutationSystem (π)
local notation "V" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology (B) (Y₀) 2 (f) j (Alg E) (F) i
local notation "Fr" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (B) (Y₀) 2 (f) j (Alg E) p e card (F) i
local notation "C" i:arg => coverFunctionRationalIso (π) (f) j (Alg E) i

local notation "Lin" => rationalLim.{1} (ℓ := 2)
local notation "frob" i:arg => (Lin).map (arithmeticDeckTowerFrobenius (k := k) r s j (Alg E) 2 i p e card)
local notation "A" i:arg t:arg => (arithmeticDeckRationalAction r s j (Alg E) 2 i t).asHom
local notation "D" => unitDeckOperators (k := k) r s j p e card hp ι


variable {Ω : Type} [Field Ω] [Algebra E Ω] (σ : Alg E ≃ₐ[E] Ω) (i : ℕ)
local notation "T" => EtaleSpecialization.coefficientTower 2 ⋙ ModuleCat.uliftFunctor.{1,0} ℤ_[2]
local notation "S" => locallyConstantCoefficient ℤ_[2] (Spec (.of (deckPairRing k r s))) ⋙
  etaleModuleDirectImage.{0,0} ℤ_[2] (Spec.algebraMap R (deckPairRing k r s))
local notation "H" => compactSupportSheafCohomology ℤ_[2] (f) j Ω (i : ℤ)
local notation "U" => (Lin).obj ((T) ⋙ (S) ⋙ (H))
local notation "extC" => ModuleCat.extendScalars.{0,0,1} ι
local notation "frΩ" => (Lin).map (arithmeticDeckTowerFrobenius (k := k) r s j Ω 2 (i : ℤ) p e card)
local notation "actΩ" t:arg => (arithmeticDeckRationalAction r s j Ω 2 (i : ℤ) t).asHom

include σ in
/-- The same complex coordinate map sees the arithmetic permutation operators
and Frobenius, even when the original chart used a different algebraic closure. -/
theorem unitDeckOperators_coordinates :
    ∃ c : (extC).obj (U) ≃ₗ[ℂ] (Fin ((D).dimension i) → ℂ),
      (∀ t x, c ((extC).map (actΩ t) x) = (D).action i t (c x)) ∧
      (∀ x, c ((extC).map (frΩ) x) = (D).frobenius i (c x)) := by
  let := arithmeticCompact_finite (B) (Y₀) (f) j p e card hp (F) (i : ℤ)
  let l := deckClosureRationalIso (k := k) r s j 2 (i : ℤ) σ
  let c := l ≪≫ (C (i : ℤ))
  refine ⟨((extC).mapIso c).toLinearEquiv.trans (Marmon.complexCoordinatesEquiv ι _).symm,?_,?_⟩
  · intro t x
    apply coordinates_intertwine ι c (actΩ t) (unitCompactAction (k := k) r s j (i : ℤ) t).asHom _ x
    have eq := deckClosureRationalIso_deck r s j 2 (i : ℤ) σ t
    change (actΩ t) ≫ l.hom ≫ (C (i : ℤ)).hom =
      (l.hom ≫ (C (i : ℤ)).hom) ≫ (C (i : ℤ)).inv ≫ (A (i : ℤ) t) ≫ (C (i : ℤ)).hom
    rw [reassoc_of% eq, Category.assoc, Iso.hom_inv_id_assoc]
  · intro x
    apply coordinates_intertwine ι c (frΩ) (Fr (i : ℤ)) _ x
    have eq := deckClosureRationalIso_frobenius (k := k) r s j 2 (i : ℤ) σ p e card
    change (frΩ) ≫ l.hom = l.hom ≫ (frob (i : ℤ)) at eq
    have eq' := coverFunctionRationalIso_frobenius (π) (f) j (Alg E) (i : ℤ) p e card
    change (frΩ) ≫ l.hom ≫ (C (i : ℤ)).hom = (l.hom ≫ (C (i : ℤ)).hom) ≫ (Fr (i : ℤ))
    change (frob (i : ℤ)) ≫ (C (i : ℤ)).hom = (C (i : ℤ)).hom ≫ (Fr (i : ℤ)) at eq'
    exact comp_intertwines eq eq'

end Unit

section Affine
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


variable (p a : ℕ) [Fact p.Prime] [CharP E p] (q : Fintype.card E = p^a) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) {Ω : Type} [Field Ω] [Algebra E Ω] (σ : Alg E ≃ₐ[E] Ω) (i : ℕ)
local notation "D" => affineUnitDeckOperators k E r s unit p a q hp ι
local notation "J" => (unitDeckCover_arithmeticModels k E r s unit).choose
local notation "T" => EtaleSpecialization.coefficientTower 2 ⋙ ModuleCat.uliftFunctor.{1,0} ℤ_[2]
local notation "S" => locallyConstantCoefficient ℤ_[2] (Spec (.of (deckPairRing k r s))) ⋙
  etaleModuleDirectImage.{0,0} ℤ_[2] (Spec.algebraMap R (deckPairRing k r s))
local notation "H" => compactSupportSheafCohomology ℤ_[2] (f₀) (J) Ω (i : ℤ)
local notation "Lin" => rationalLim.{1} (ℓ := 2)
local notation "extC" => ModuleCat.extendScalars.{0,0,1} ι
local notation "fr" => (Lin).map (arithmeticDeckTowerFrobenius (k := k) r s (J) Ω 2 (i : ℤ) p a q)
local notation "act" t:arg => (arithmeticDeckRationalAction r s (J) Ω 2 (i : ℤ) t).asHom

include σ in
theorem affineUnitDeckOperators_coordinates :
    ∃ c : (extC).obj ((Lin).obj ((T) ⋙ (S) ⋙ (H))) ≃ₗ[ℂ] (Fin ((D).dimension i) → ℂ),
      (∀ t x, c ((extC).map (act t) x) = (D).action i t (c x)) ∧
      ∀ x, c ((extC).map (fr) x) = (D).frobenius i (c x) := by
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
  exact unitDeckOperators_coordinates (k := k) r s (J) p a q hp ι σ i

end Affine
end DimensionGrowth.Deligne
