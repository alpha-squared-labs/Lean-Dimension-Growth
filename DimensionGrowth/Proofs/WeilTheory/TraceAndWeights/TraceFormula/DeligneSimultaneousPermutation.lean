/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneProductPermutationSheaf
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitDeckCover
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteCompactification
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilProductSheets
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck

/-! The simultaneous additive and quadratic root cover on a unit chart
represents the product in the small étale site. Its finite direct image
is the tensor of the two geometric permutation sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
namespace DimensionGrowth.Deligne
open EtaleCompactSections ArtinSchreierTwist EllipticHalving
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Nontrivial R] [Algebra k R]
    (r s : R) (unit : IsUnit s) (two : IsUnit (2 : R))
local notation "T" => ArtinSchreierTwist.Cover k r
local notation "A" => deckPairRing k r s
local notation "AS" => ArtinSchreierTwist.siteObject k r (finiteEtale_fibre k R r).1
local notation "KU" => KummerSign.siteObject s (KummerSign.cover_finiteEtale s unit two).1
local notation "TA" => AffineEtaleStalk.siteObject R (A) (unitDeckCover_etaleBasis k r s unit two).1

/-- Both projections of the simultaneous root chart have the universal
property of the product over the original base scheme. -/
def deckPairEtaleProduct : (TA) ≅ (AS) ⨯ (KU) := by
  let e := KummerSign.coverBaseChange (B := (T)) s (algebraMap R (T) s) rfl
  let h := (AffineEtaleStalk.etaleChartBasePullback e).flip
  let hp := coverProduct_isPullback (AS) (KU)
  let iso := h.isoIsPullback _ _ hp
  refine MorphismProperty.Over.isoMk iso ?_
  rw [← MorphismProperty.Over.w (prod.fst : (AS) ⨯ (KU) ⟶ (AS)),← Category.assoc,
    h.isoIsPullback_hom_fst _ _ hp]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R (T) (A)).symm)

variable (Λ : Type) [CommRing Λ]
local notation "P" => freeSections Λ (Spec (.of R)) ⋙ presheafToSheaf (Spec (.of R)).smallEtaleTopology (ModuleCat.{0} Λ)
local notation "C₀" => (constantSheaf (TA).left.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)
local notation "D" => (etaleModuleDirectImage (TA).hom Λ).obj (C₀)

/-- The two marked permutation factors come from the single arithmetic
cover used to compute Frobenius on the closed fibre. -/
def deckPairPermutationTensor :
    coverPermutationSheaf Λ (TA) ≅ coverPermutationSheaf Λ (AS) ⊗ coverPermutationSheaf Λ (KU) :=
  (P).mapIso (deckPairEtaleProduct (k := k) r s unit two) ≪≫ productPermutationSheaf (AS) (KU) Λ

/-- Finite direct image on the actual two-root affine scheme, over arbitrary
commutative coefficients in the small universe. -/
def deckPairPermutationDirectImage : coverPermutationSheaf Λ (TA) ≅ (D) := by
  let data := unitDeckCover_etaleBasis k r s unit two
  let et := data.1
  let basis := data.2.some.reindex finProdFinEquiv
  have : IsFinite (TA).hom := (unitDeckCover_finiteEtale k r s unit two).1
  let split := finiteEtaleBasisSheets et basis
  let sheets := split.choose_spec.choose_spec.choose_spec
  exact permutationGeometricDirectImageIso (TA) Λ split.choose_spec.choose_spec.choose sheets.choose sheets.choose_spec

/-- The finite-direct-image identification respects the action of every
automorphism of the simultaneous cover, with inverse geometric pullback. -/
theorem deckPairPermutationDirectImage_deck (d : (TA) ≅ (TA)) :
    (P).map d.hom ≫ (deckPairPermutationDirectImage (k := k) r s unit two Λ).hom =
      (deckPairPermutationDirectImage (k := k) r s unit two Λ).hom ≫
        schemeConstantDeck (TA) Λ (coverDeckSchemeIso (TA) d.symm) (MorphismProperty.Over.w d.inv) := by
  have : IsFinite (TA).hom := (unitDeckCover_finiteEtale k r s unit two).1
  let data := unitDeckCover_etaleBasis k r s unit two
  let split := finiteEtaleBasisSheets data.1 (data.2.some.reindex finProdFinEquiv)
  let sheets := split.choose_spec.choose_spec.choose_spec
  exact permutationGeometricDirectImageIso_deck (TA) Λ split.choose_spec.choose_spec.choose sheets.choose sheets.choose_spec d

def deckPairTensorDirectImage : coverPermutationSheaf Λ (AS) ⊗ coverPermutationSheaf Λ (KU) ≅ (D) :=
  (deckPairPermutationTensor (k := k) r s unit two Λ).symm ≪≫ deckPairPermutationDirectImage (k := k) r s unit two Λ

/-- On the tensor of the two permutation sheaves independent deck maps
give inverse pullback along the corresponding automorphism of the actual
simultaneous cover. -/
theorem deckPairTensorDirectImage_deck (a : (AS) ⟶ (AS)) (b : (KU) ⟶ (KU)) (d : (TA) ≅ (TA))
    (action : d.hom ≫ (deckPairEtaleProduct (k := k) r s unit two).hom =
      (deckPairEtaleProduct (k := k) r s unit two).hom ≫ prod.map a b) :
    ((P).map a ⊗ₘ (P).map b) ≫ (deckPairTensorDirectImage (k := k) r s unit two Λ).hom =
      (deckPairTensorDirectImage (k := k) r s unit two Λ).hom ≫
        schemeConstantDeck (TA) Λ (coverDeckSchemeIso (TA) d.symm) (MorphismProperty.Over.w d.inv) := by
  let iso := deckPairEtaleProduct (k := k) r s unit two
  let m := productPermutationSheaf (AS) (KU) Λ
  let t := deckPairPermutationTensor (k := k) r s unit two Λ
  let e := deckPairPermutationDirectImage (k := k) r s unit two Λ
  let f := (P).map a ⊗ₘ (P).map b
  have w := (P).congr_map action
  rw [(P).map_comp,(P).map_comp] at w
  have sq : (P).map d.hom ≫ t.hom = t.hom ≫ f := by
    change (P).map d.hom ≫ (P).map iso.hom ≫ m.hom = ((P).map iso.hom ≫ m.hom) ≫ f
    rw [← Category.assoc,w,Category.assoc,productPermutationSheaf_map,Category.assoc]
  change f ≫ t.inv ≫ e.hom = (t.inv ≫ e.hom) ≫ _
  apply (cancel_epi t.hom).mp
  rw [← Category.assoc,← sq,Category.assoc,t.hom_inv_id_assoc,← Category.assoc,t.hom_inv_id_assoc]
  exact deckPairPermutationDirectImage_deck r s unit two Λ d

end DimensionGrowth.Deligne
