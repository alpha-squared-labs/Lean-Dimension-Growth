/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverInverseDeck
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageDeck
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilFrobeniusEquivalence
public import TauCeti.CategoryTheory.Sites.CoverLifting
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-! A sectionwise comparison between the free permutation sheaf and the
constant sheaf on the covering scheme pushed down to the base. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} (V : S.Etale)
attribute [local instance] sliceDense
local instance : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
  MorphismProperty.IsMultiplicative.toIsStableUnderComposition
local notation "bc" => etaleBaseChange V.hom
local notation "u" => MorphismProperty.Over.map ⊤ V.prop
local notation "J" => S.smallEtaleTopology
local notation "K" => V.left.smallEtaleTopology

-- TauCeti's Etale.Over.Basic proves both assertions using the slice equivalence.
local instance : (u).IsContinuous K J :=
  let e : (sliceEquiv V).inverse ⋙ Over.forget V ≅ u := MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V
  have := Functor.isContinuous_comp (sliceEquiv V).inverse (Over.forget V) K ((J).over V) J
  Functor.isContinuous_of_iso e K J
local instance : (u).IsCocontinuous K J :=
  let e : (sliceEquiv V).inverse ⋙ Over.forget V ≅ u := MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V
  have := isCocontinuous_comp (L := J) (sliceEquiv V).inverse (Over.forget V) K ((J).over V)
  Functor.IsCocontinuous.of_iso e

/-- The test object for the actual direct image is the site product after
forgetting the projection to the cover. -/
def coverBaseProduct (U : S.Etale) : (u).obj ((bc).obj U) ≅ V ⨯ U :=
  let p := (coverProduct_isPullback V U).flip
  MorphismProperty.Over.isoMk p.isoPullback.symm (by
    change p.isoPullback.inv ≫ (V ⨯ U).hom = pullback.snd U.hom V.hom ≫ V.hom
    rw [← MorphismProperty.Over.w (prod.fst : V ⨯ U ⟶ V), p.isoPullback_inv_snd_assoc])

@[reassoc] theorem coverBaseProduct_fst (U : S.Etale) :
    (coverBaseProduct V U).hom.left ≫ (prod.fst : V ⨯ U ⟶ V).left = pullback.snd U.hom V.hom :=
  (coverProduct_isPullback V U).flip.isoPullback_inv_snd

@[reassoc] theorem coverBaseProduct_snd (U : S.Etale) :
    (coverBaseProduct V U).hom.left ≫ (prod.snd : V ⨯ U ⟶ U).left = pullback.fst U.hom V.hom :=
  (coverProduct_isPullback V U).flip.isoPullback_inv_fst

def coverBaseProducts : bc ⋙ u ≅ prod.functor.obj V :=
  NatIso.ofComponents (coverBaseProduct V) (fun {U W} f ↦ by
    apply prod.hom_ext
    · apply MorphismProperty.Over.Hom.ext
      change ((bc).map f).left ≫ (coverBaseProduct V W).hom.left ≫ _ = _
      rw [coverBaseProduct_fst]
      change pullback.lift _ _ _ ≫ _ = ((coverBaseProduct V U).hom ≫ _ ≫ prod.fst).left
      simpa using (coverBaseProduct_fst V U).symm
    · apply MorphismProperty.Over.Hom.ext
      change ((bc).map f).left ≫ (coverBaseProduct V W).hom.left ≫ _ = _
      rw [coverBaseProduct_snd]
      change pullback.lift _ _ _ ≫ _ = ((coverBaseProduct V U).hom ≫ _ ≫ prod.snd).left
      simpa using congrArg (· ≫ f.left) (coverBaseProduct_snd V U).symm)

variable (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "unitModule" => ModuleCat.of R R
local notation "L" => (constantSheaf J M).obj unitModule
local notation "C" => (constantSheaf K M).obj unitModule
local notation "res" => (u).sheafPushforwardContinuous M K J
local instance coverModuleSheafification (Y : Scheme.{0}) : HasWeakSheafify Y.smallEtaleTopology M := inferInstance
local instance coverModuleLocalBijectivity (Y : Scheme.{0}) :
    Y.smallEtaleTopology.WEqualsLocallyBijective M := inferInstance

/-- The coefficient comparison on the covering scheme sends each
literal constant to the same constant on the underlying base object. -/
def coverRestrictionConstant : (res).obj L ≅ C :=
  have : (K).WEqualsLocallyBijective M := coverModuleLocalBijectivity R V.left
  have : (J).WEqualsLocallyBijective M := coverModuleLocalBijectivity R S
  have : HasWeakSheafify K M := coverModuleSheafification R V.left
  have : HasWeakSheafify J M := coverModuleSheafification R S
  (u).sheafPushforwardContinuousPresheafToSheafIso (A := M) K J ((Functor.const S.Etaleᵒᵖ).obj unitModule)

theorem coverRestrictionConstant_inv_app (W : V.left.Etaleᵒᵖ) :
    (toSheafify K ((Functor.const _).obj unitModule)).app W ≫ (coverRestrictionConstant V R).inv.hom.app W =
      (toSheafify J ((Functor.const _).obj unitModule)).app ((u).op.obj W) :=
  have : (K).WEqualsLocallyBijective M := coverModuleLocalBijectivity R V.left
  have : (J).WEqualsLocallyBijective M := coverModuleLocalBijectivity R S
  have : HasWeakSheafify K M := coverModuleSheafification R V.left
  have : HasWeakSheafify J M := coverModuleSheafification R S
  NatTrans.congr_app ((u).toSheafify_sheafPushforwardContinuousPresheafToSheafIso_inv_hom (A := M) K J
    ((Functor.const _).obj unitModule)) W

def geometricConstantDirectImageIso :
    (coverDirectImage M V).obj ((L).over V) ≅ (etaleModuleDirectImage V.hom R).obj C :=
  let f : (coverDirectImage M V).obj ((L).over V) ≅ (etaleModuleDirectImage V.hom R).obj ((res).obj L) :=
    (fullyFaithfulSheafToPresheaf J M).preimageIso
    (Functor.isoWhiskerRight (NatIso.op (coverBaseProducts V)) (L).obj)
  f ≪≫ (etaleModuleDirectImage V.hom R).mapIso (coverRestrictionConstant V R)

/-- The geometric permutation comparison, computed on the actual fibre
product and on the constant coefficients there. -/
def permutationGeometricDirectImageIso [IsFinite V.hom] {T : S.Etale} {I : Type} [Finite I]
    (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V)) (enum : enumeratesCoverSheets V sheet) :
    coverPermutationSheaf R V ≅ (etaleModuleDirectImage V.hom R).obj C :=
  permutationDirectImageIso R V surj sheet enum ≪≫ geometricConstantDirectImageIso V R

abbrev coverDeckSchemeIso (d : V ≅ V) : V.left ≅ V.left :=
  (Scheme.Etale.forget S ⋙ Over.forget S).mapIso d

variable (a : V.left ≅ V.left) (ha : a.hom ≫ V.hom = V.hom)

/-- After forgetting to the base scheme, changing the structural map of
a test object by a deck automorphism is the identity on the test scheme. -/
def coverDeckForget : openSite a.hom ⋙ u ≅ u :=
  NatIso.ofComponents (fun W ↦ MorphismProperty.Over.isoMk (Iso.refl W.left) (by
    change 𝟙 _ ≫ W.hom ≫ V.hom = (W.hom ≫ a.hom) ≫ V.hom
    rw [Category.id_comp,Category.assoc,ha])) (fun _ ↦ by
      apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

def coverForgetDeckAction : (res).obj L ⟶ (isoRestriction a M).obj ((res).obj L) :=
  ⟨Functor.whiskerRight (NatTrans.op (coverDeckForget V a ha).hom) (L).obj⟩

/-- Restriction of constants commutes with the geometric deck transport,
including on disconnected test schemes where sections need only be locally constant. -/
theorem coverRestrictionConstant_deck :
    (coverRestrictionConstant V R).inv ≫ coverForgetDeckAction V R a ha =
      isoRestrictionConstant a M unitModule ≫ (isoRestriction a M).map (coverRestrictionConstant V R).inv := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext K _ _ ((isoRestriction a M).obj ((res).obj L)).property
  ext W : 2
  change _ ≫ (coverRestrictionConstant V R).inv.hom.app W ≫
      (L).obj.map ((coverDeckForget V a ha).hom.app W.unop).op =
    _ ≫ (isoRestrictionConstant a M unitModule).hom.app W ≫ (coverRestrictionConstant V R).inv.hom.app _
  rw [← Category.assoc, coverRestrictionConstant_inv_app, toSheafify_app_const_comp_map,
    ← Category.assoc]
  have h := NatTrans.congr_app (toSheafify_sheafifyLift K
    (Functor.whiskerLeft (openSite a.hom).op (toSheafify K ((Functor.const _).obj unitModule)))
      ((isoRestriction a M).obj C).property) W
  change (toSheafify K ((Functor.const V.left.Etaleᵒᵖ).obj unitModule)).app W ≫ (isoRestrictionConstant a M unitModule).hom.app W =
    (toSheafify K ((Functor.const _).obj unitModule)).app ((openSite a.hom).op.obj W) at h
  rw [h]
  exact (coverRestrictionConstant_inv_app V R _).symm

theorem coverBaseProduct_deck (d : V ≅ V) (U : S.Etale) :
    let a := coverDeckSchemeIso V d
    let ha : a.hom ≫ V.hom = V.hom := MorphismProperty.Over.w d.hom
    (coverDeckForget V a ha).hom.app ((bc).obj U) ≫ (coverBaseProduct V U).hom ≫ prod.map d.hom (𝟙 U) =
      (u).map (deckNeighbourhood V.hom a ha U).hom ≫ (coverBaseProduct V U).hom := by
  dsimp only
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst]
    apply MorphismProperty.Over.Hom.ext
    change 𝟙 _ ≫ (coverBaseProduct V U).hom.left ≫ (prod.fst : V ⨯ U ⟶ V).left ≫ d.hom.left =
      _ ≫ (coverBaseProduct V U).hom.left ≫ (prod.fst : V ⨯ U ⟶ V).left
    rw [Category.id_comp, coverBaseProduct_fst_assoc, coverBaseProduct_fst]
    exact (deckNeighbourhood_snd V.hom (coverDeckSchemeIso V d) (MorphismProperty.Over.w d.hom) U).symm
  · simp only [Category.assoc, prod.map_snd, Category.comp_id]
    apply MorphismProperty.Over.Hom.ext
    change 𝟙 _ ≫ (coverBaseProduct V U).hom.left ≫ (prod.snd : V ⨯ U ⟶ U).left =
      _ ≫ (coverBaseProduct V U).hom.left ≫ (prod.snd : V ⨯ U ⟶ U).left
    rw [Category.id_comp, coverBaseProduct_snd]
    exact (deckNeighbourhood_fst V.hom (coverDeckSchemeIso V d) (MorphismProperty.Over.w d.hom) U).symm

/-- On the actual finite direct image, pull back along the deck map and
identify the pulled constant coefficients by their literal sections. -/
def schemeConstantDeck :
    (etaleModuleDirectImage V.hom R).obj C ⟶ (etaleModuleDirectImage V.hom R).obj C :=
  (directImageDeckComparison V.hom a ha M).hom.app C ≫
    (etaleModuleDirectImage V.hom R).map (inv (isoRestrictionConstant a M unitModule))

private theorem geometricConstantDirectImageIso_deck (d : V ≅ V) (U : S.Etale) :
    let a := coverDeckSchemeIso V d
    let ha : a.hom ≫ V.hom = V.hom := MorphismProperty.Over.w d.hom
    let read := (geometricConstantDirectImageIso V R).hom.hom.app (op U)
    (L).obj.map (prod.map d.hom (𝟙 U)).op ≫ read =
      read ≫ (schemeConstantDeck V R a ha).hom.app (op U) := by
  let a := coverDeckSchemeIso V d
  let ha : a.hom ≫ V.hom = V.hom := MorphismProperty.Over.w d.hom
  let W := (bc).obj U
  let W' := (openSite a.hom).obj W
  let c := coverRestrictionConstant V R
  let θ := asIso (isoRestrictionConstant a M unitModule)
  let P := (coverBaseProduct V U).hom
  let n := (deckNeighbourhood V.hom a ha U).hom
  let f := (coverDeckForget V a ha).hom.app W
  let g := prod.map d.hom (𝟙 U)
  change (L).obj.map g.op ≫ (L).obj.map P.op ≫ c.hom.hom.app (op W) =
    ((L).obj.map P.op ≫ c.hom.hom.app (op W)) ≫
      ((directImageDeckComparison V.hom a ha M).hom.app C).hom.app (op U) ≫ θ.inv.hom.app (op W)
  rw [directImageDeckComparison_app]
  let ce := ((sheafToPresheaf _ M).mapIso c)
  let te := ((sheafToPresheaf _ M).mapIso θ)
  have t (Q) := (te.app Q).inv_hom_id
  have cinv (Q) := (ce.app Q).hom_inv_id
  have eq := NatTrans.congr_app (congrArg (·.hom) (coverRestrictionConstant_deck V R a ha)) (op W)
  change c.inv.hom.app (op W) ≫ (L).obj.map f.op =
    θ.hom.hom.app (op W) ≫ c.inv.hom.app (op W') at eq
  apply (cancel_mono ((te.app (op W)).hom)).mp
  apply (cancel_mono ((ce.app (op W')).inv)).mp
  change ((_ ≫ _ ≫ c.hom.hom.app (op W)) ≫ θ.hom.hom.app (op W)) ≫ c.inv.hom.app (op W') =
    (((_ ≫ c.hom.hom.app (op W)) ≫ (C).obj.map n.op ≫ θ.inv.hom.app (op W)) ≫ θ.hom.hom.app (op W)) ≫ c.inv.hom.app (op W')
  change ∀ Q, θ.inv.hom.app Q ≫ θ.hom.hom.app Q = 𝟙 _ at t
  change ∀ Q, c.hom.hom.app Q ≫ c.inv.hom.app Q = 𝟙 _ at cinv
  simp only [Category.assoc, t, ← eq]
  have unit : 𝟙 (((isoRestriction a M).obj C).obj.obj (op W)) ≫ c.inv.hom.app (op W') =
      c.inv.hom.app (op W') := Category.id_comp _
  rw [unit]
  have nat := c.inv.hom.naturality n.op
  change (C).obj.map n.op ≫ c.inv.hom.app (op W') =
    c.inv.hom.app (op W) ≫ (L).obj.map ((u).map n).op at nat
  rw [nat, ← Category.assoc (c.hom.hom.app _), cinv, Category.id_comp,
    ← Category.assoc (c.hom.hom.app _), cinv, Category.id_comp]
  simp only [← Functor.map_comp, ← op_comp]
  exact congrArg (fun h ↦ (L).obj.map h.op) (coverBaseProduct_deck V d U)

set_option maxHeartbeats 900000 in
/-- A positive permutation of sheets acts on the genuine scheme direct
image by pullback along the inverse deck automorphism. -/
theorem permutationGeometricDirectImageIso_deck [IsFinite V.hom] {T : S.Etale} {I : Type} [Finite I]
    (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V)) (enum : enumeratesCoverSheets V sheet)
    (d : V ≅ V) :
    let P := freeSections R S ⋙ presheafToSheaf J M
    let cmp := (permutationGeometricDirectImageIso V R surj sheet enum).hom
    P.map d.hom ≫ cmp =
      cmp ≫ schemeConstantDeck V R (coverDeckSchemeIso V d.symm) (MorphismProperty.Over.w d.inv) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let p := (permutationDirectImageIso R V surj sheet enum).hom.hom.app U
  let c := (geometricConstantDirectImageIso V R).hom.hom.app U
  change c (p (((freeSections R S ⋙ presheafToSheaf J M).map d.hom).hom.app U x)) =
    (schemeConstantDeck V R _ _).hom.app U (c (p x))
  rw [permutationDirectImageIso_deck R d surj sheet enum U.unop x]
  exact ConcreteCategory.congr_hom (geometricConstantDirectImageIso_deck V R d.symm U.unop) (p x)

end DimensionGrowth.EtaleCompactSections
