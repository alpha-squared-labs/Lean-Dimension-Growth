/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DelignePermutationCoverIsomorphism
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderValueProjector
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneProductDeckCoordinates

/-! Realize the arithmetic deck action on the entire positive coefficient
tower by inverse permutations of the sheets of the simultaneous cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r s : A)
    (unit : IsUnit s) (two : IsUnit (2 : A)) (R : Type) [CommRing R]
local notation "Z" => deckPairRing k r s
local notation "X" => Spec (.of A)
local notation "et" => (unitDeckCover_etaleBasis k r s unit two).1
local notation "V" => AffineEtaleStalk.siteObject A (Z) (et)
local notation "π" => Spec.algebraMap A (Z)
local notation "up" => ModuleCat.uliftFunctor.{1,0} R
local notation "liftSh" => sheafCompose (X).smallEtaleTopology (up)
local notation "perm" => permutationValueSheaf (Λ := R) (V)
local notation "funct" => (up) ⋙ locallyConstantCoefficient R (Spec (.of (Z))) ⋙
  Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R (π)
local notation "d" g:arg => (arithmeticDeckSiteIso r s unit two g).symm
local notation "sheetDeck" g:arg => Functor.whiskerRight (permutationValueDeck (Λ := R) (V) (d g).hom) (liftSh)
local notation "functionsDeck" g:arg => Functor.whiskerLeft (up) (coefficientFunctionDeckMap R r s g)

@[no_expose] def orderCoverLift (M : ModuleCat.{0} R) : (liftSh).obj (smallCoverFunctions (V) M) ≅ (funct).obj M :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (coverFunctionLift (V) M)

def coverValueIso (M : ModuleCat.{0} R) : (perm).obj M ≅ smallCoverFunctions (V) M := by
  letI : IsFinite (V).hom := (unitDeckCover_finiteEtale k r s unit two).1
  let data := unitDeckCover_etaleBasis k r s unit two
  let split := EtaleCompactSections.finiteEtaleBasisSheets data.1 (data.2.some.reindex finProdFinEquiv)
  let sheets := split.choose_spec.choose_spec.choose_spec
  have := permutationToCoverFunctions_isIso (V) M split.choose_spec.choose_spec.choose sheets.choose sheets.choose_spec
  exact asIso (permutationToCoverFunctions (V) M)

/-- Over an invertible Kummer parameter, the geometric sheaf on the actual
two-root cover represents the arithmetic coefficient functions at every level. -/
def arithmeticCoverSheetIso : (perm) ⋙ (liftSh) ≅ funct := by
  letI : IsFinite (V).hom := (unitDeckCover_finiteEtale k r s unit two).1
  exact NatIso.ofComponents (fun M ↦ (liftSh).mapIso (coverValueIso r s unit two R M) ≪≫ orderCoverLift r s unit two R M) (by
    intro M N u
    let cu := coverFunctionsChange (V) M u
    let h := (liftSh).congr_map (permutationToCoverFunctions_changeValues (V) M u)
    rw [Functor.map_comp,Functor.map_comp] at h
    change (liftSh).map ((perm).map u) ≫ (liftSh).map (permutationToCoverFunctions (V) N) ≫ _ =
      ((liftSh).map (permutationToCoverFunctions (V) M) ≫ _) ≫ _
    rw [← Category.assoc,h,Category.assoc,Category.assoc]
    apply congrArg
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    rfl)

theorem arithmeticCoverSheetIso_deck (g : PhaseDeck k) :
    (sheetDeck g) ≫ (arithmeticCoverSheetIso r s unit two R).hom =
      (arithmeticCoverSheetIso r s unit two R).hom ≫ (functionsDeck g) := by
  let : IsFinite (V).hom := (unitDeckCover_finiteEtale k r s unit two).1
  apply NatTrans.ext
  funext M
  let h := (liftSh).congr_map (permutationToCoverFunctions_deck (V) (d g) M)
  rw [Functor.map_comp,Functor.map_comp] at h
  change (liftSh).map ((permutationValueDeck (V) (d g).hom).app M) ≫ (liftSh).map (permutationToCoverFunctions (V) M) ≫ _ =
    ((liftSh).map (permutationToCoverFunctions (V) M) ≫ _) ≫ _
  rw [← Category.assoc,h,Category.assoc,Category.assoc]
  apply congrArg
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  rfl

end DimensionGrowth.Deligne
