/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUniversalSheets
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTensorDeckCoordinates

/-! The joint arithmetic deck action on the full permutation tensor
tower agrees with pullback of functions on the two-root cover. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Sheaf.monoidalCategory
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r s : A)
    (unit : IsUnit s) (two : IsUnit (2:A))
local notation "X" => Spec (.of A)
local notation "Λ₀" => Integral k
local notation "T" => EndpointOrthogonality.regularCoefficientDiagram k
local notation "U" => siteObject k r (finiteEtale_fibre k A r).1
local notation "val" => permutationValueSheaf (Λ := Λ₀) (U)
local notation "D" => universalPermutationTower (k := k) r
local notation "quad" => KummerSign.permutationSheaf s (KummerSign.cover_finiteEtale s unit two).1 (Λ₀)
local notation "normal" => (T) ⋙ (val) ⋙ tensorRight (quad)
local notation "joint" => (D) ⋙ tensorCoefficientRight (quad)
local notation "lift" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ₀))
local notation "z" g:arg => Functor.whiskerLeft (T) (coordinateTensorDeck r s unit two (Λ₀) g)
local notation "functions" g:arg => Functor.whiskerLeft (T) (Functor.whiskerLeft (ModuleCat.uliftFunctor.{1,0} (Λ₀))
    (coefficientFunctionDeckMap (Λ₀) r s g))
local notation "universal" => universalSheetFunctionsIso (k := k) r s unit two

def universalTensorCoordinates : normal ≅ joint :=
  Functor.isoWhiskerLeft ((T) ⋙ (val)) (coefficientTensorSheafIso (quad)).symm ≪≫
    Functor.isoWhiskerRight (universalPermutationValuesIso r) (tensorCoefficientRight (quad))
local notation "c" => universalTensorCoordinates (k := k) r s unit two

def universalJointDeck (g : PhaseDeck k) : joint ⟶ joint := (c).inv ≫ (z g) ≫ (c).hom

private theorem swapIso {C : Type*} [Category* C] {V W : C} (j : V ≅ W) {a : V ⟶ V} {b : W ⟶ W}
    (h : a ≫ j.hom = j.hom ≫ b) : b ≫ j.inv = j.inv ≫ a := by
  apply (cancel_epi j.hom).mp
  rw [← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]

/-- The comparison of sheaves intertwines each specified deck element
before taking cohomology, also at precision zero. -/
theorem universalSheetFunctionsIso_deck (g : PhaseDeck k) :
    Functor.whiskerRight (universalJointDeck r s unit two g) (lift) ≫ (universal).hom =
      (universal).hom ≫ (functions g) := by
  apply NatTrans.ext
  funext n
  let M := (T).obj n
  let v := (c).app n
  let S₁ := (simultaneousValueTensorIso (k := k) r s unit two (Λ₀)).app M
  let S₂ := (arithmeticCoverSheetIso (k := k) r s unit two (Λ₀)).app M
  let b := (coordinateTensorDeck r s unit two (Λ₀) g).app M
  let a := (permutationValueDeck _ (arithmeticDeckSiteIso r s unit two g).inv).app M
  have h₁ : a ≫ S₁.hom = S₁.hom ≫ b := NatTrans.congr_app (simultaneousValueTensorIso_inverseDeck r s unit two (Λ₀) g) M
  have h₂ := NatTrans.congr_app (arithmeticCoverSheetIso_deck r s unit two (Λ₀) g) M
  have eq : (universal).hom.app n = (lift).map v.inv ≫ (lift).map S₁.inv ≫ S₂.hom := by
    change (lift).map _ ≫ (lift).map _ ≫ (lift).map S₁.inv ≫ S₂.hom = (lift).map (_ ≫ _) ≫ _
    rw [(lift).map_comp,Category.assoc]
    rfl
  change (lift).map (v.inv ≫ b ≫ v.hom) ≫ (universal).hom.app n = (universal).hom.app n ≫ _
  rw [eq,(lift).map_comp,(lift).map_comp]
  simp only [Category.assoc]
  rw [show (lift).map v.hom ≫ (lift).map v.inv ≫ _ = _ from ((lift).mapIso v).hom_inv_id_assoc _]
  have hb := (congrArg (lift).map (swapIso S₁ h₁))
  simp only [Functor.map_comp] at hb
  change (lift).map v.inv ≫ (lift).map b ≫ (lift).map S₁.inv ≫ S₂.hom = _
  rw [← Category.assoc ((lift).map b),hb,Category.assoc]
  change _ ≫ _ ≫ ((lift).map a ≫ S₂.hom) = _
  rw [show (lift).map a ≫ S₂.hom = _ from h₂]
  rfl

end DimensionGrowth.Deligne
