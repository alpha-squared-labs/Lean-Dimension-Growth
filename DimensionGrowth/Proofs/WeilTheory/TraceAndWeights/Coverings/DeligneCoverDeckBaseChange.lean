/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticPermutationTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IntegralTwistedFrobeniusTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantTwistedFrobeniusFix

/-! Pullback of the arithmetic deck operator under integral base change. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (Λ : Type) [CommRing Λ] (M : ModuleCat.{1} Λ) {X X' Y Y' : Scheme.{0}}
    (s : X ⟶ X) (s' : X' ⟶ X') (g : X' ⟶ X) (w : s' ≫ g = g ≫ s)
local notation "pb" i:arg => etaleModuleInverseImage.{0,0} Λ i
local notation "pf" i:arg => etaleModuleDirectImage.{0,0} Λ i
local notation "K₀" => etaleModuleConstantSheaf.{0,0} Λ M X
local notation "k₀" => (etaleModuleInverseImageConstantIso.{0,0} Λ g).app M
local notation "c₀" Z:arg => (constantCoefficientFunctionsIso Λ Z).app M
local notation "βₛ" => etaleModuleBaseChange Λ s s' g g w
local notation "L" i:arg => locallyConstantToDirectImage.{0,0} Λ M i
local notation "C" i:arg => constantSelfMapTwist.{0,0} Λ M i
local notation "t₀" => (pb g).map (C s) ≫ (βₛ).app (K₀)

private theorem constantDeckSquare :
    (k₀).hom ≫ (C s') = (t₀) ≫ (pf s').map (k₀).hom := by
  have fix : transportedConstantTwist.{0,0} Λ M g s' (t₀) = (C s') := by
    apply constantSheaf_hom_ext Λ M
    obtain ⟨ρ,hρ⟩ := exists_pulledBackConstantSection_comp_etaleModuleBaseChange Λ M s s' g w
    rw [constantSheafSection_comp_transportedConstantTwist Λ M g s' (t₀) ρ (by
      simpa only [ObjectProperty.FullSubcategory.comp_hom,NatTrans.comp_app,Category.assoc] using hρ),
      constantSheafSection_comp_constantSelfMapTwist]
  change (k₀).inv ≫ (t₀) ≫ _ = _ at fix
  rw [← fix,Iso.hom_inv_id_assoc]

set_option maxHeartbeats 1200000 in
theorem coefficientFunctionsPullback_deck :
    ((coefficientFunctionsPullback Λ g).app M).hom ≫ (L s') =
      (pb g).map (L s) ≫ (βₛ).app ((locallyConstantCoefficient Λ X).obj M) ≫
        (pf s').map ((coefficientFunctionsPullback Λ g).app M).hom := by
  let a := (c₀ X).inv
  let b := (k₀).hom
  let c := (c₀ X').hom
  have h₁ := constantSheafToLocallyConstant_comp_locallyConstantToDirectImage.{0,0} Λ M s
  have h₂ := constantSheafToLocallyConstant_comp_locallyConstantToDirectImage.{0,0} Λ M s'
  change c ≫ _ = _ ≫ (pf s').map c at h₂
  have h₃ := constantDeckSquare Λ M s s' g w
  have ha : a ≫ (C s) = (L s) ≫ (pf s).map a := by
    apply (cancel_epi (c₀ X).hom).mp
    change (c₀ X).hom ≫ (L s) = (C s) ≫ (pf s).map (c₀ X).hom at h₁
    rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp,← Category.assoc]
    rw [h₁,Category.assoc,← Functor.map_comp]
    simp only [a, Iso.hom_inv_id]
    rw [(pf s).map_id,Category.comp_id]
  have nat := (βₛ).naturality a
  change (pb g).map ((pf s).map a) ≫ _ = _ ≫ (pf s').map ((pb g).map a) at nat
  change ((pb g).map a ≫ b ≫ c) ≫ _ = _ ≫ _ ≫ (pf s').map ((pb g).map a ≫ b ≫ c)
  simp only [Functor.map_comp,Category.assoc]
  rw [h₂,← Category.assoc b, h₃]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc,ha,Functor.map_comp,Category.assoc,reassoc_of% nat]

variable (i : X ⟶ Y) (i' : X' ⟶ Y') (b : Y' ⟶ Y) (sq : IsPullback i' g b i)
    (hi : s ≫ i = i) (hi' : s' ≫ i' = i') [IsIntegralHom i]
local notation "N" => (locallyConstantCoefficient Λ X).obj M
local notation "N'" => (locallyConstantCoefficient Λ X').obj M
local notation "cmp" => (coverFunctionsBaseChange Λ i i' b g sq).app M
local notation "D" => (coverFunctionMap Λ i i s hi).app M
local notation "D'" => (coverFunctionMap Λ i' i' s' hi').app M

set_option maxHeartbeats 1000000 in
include w in
/-- Integral base change intertwines the given arithmetic endomorphism
of the permutation sheaf itself with geometric pullback by its lift. -/
theorem coverFunctionsBaseChange_deck : (cmp).hom ≫ (D') = (pb b).map (D) ≫ (cmp).hom := by
  let β := etaleModuleBaseChange Λ i i' b g sq.w
  let c := ((coefficientFunctionsPullback Λ g).app M).hom
  let q := (etaleModuleDirectImageComp.{0,0} Λ s i i hi.symm).hom
  let q' := (etaleModuleDirectImageComp.{0,0} Λ s' i' i' hi'.symm).hom
  have past := etaleModuleBaseChange_comp_directImageComp Λ i i' b g s s' sq.w w hi.symm hi'.symm (N)
  have H := coefficientFunctionsPullback_deck Λ M s s' g w
  have h := (pf i').congr_map H
  simp only [Functor.map_comp] at h
  have hn := β.naturality (L s)
  change (pb b).map ((pf i).map (L s)) ≫ _ = β.app (N) ≫ _ at hn
  change β.app ((pf s).obj (N)) ≫ (pf i').map ((βₛ).app (N)) ≫ q'.app _ =
    (pb b).map (q.app (N)) ≫ β.app (N) at past
  simp only [Functor.comp_map] at hn
  have hq := q'.naturality c
  change (pf i').map ((pf s').map c) ≫ q'.app _ = _ ≫ (pf i').map c at hq
  change (β.app (N) ≫ (pf i').map c) ≫ (D') = (pb b).map (D) ≫ β.app (N) ≫ (pf i').map c
  rw [show (D) = (pf i).map (L s) ≫ q.app (N) from locallyConstantPushforwardMap_eq_map_comp Λ M i s hi,
      show (D') = (pf i').map (L s') ≫ q'.app (N') from locallyConstantPushforwardMap_eq_map_comp Λ M i' s' hi']
  simp only [Functor.map_comp,Category.assoc]
  rw [← Category.assoc ((pf i').map c),h]
  simp only [Category.assoc]
  rw [hq,← reassoc_of% past]
  exact (reassoc_of% hn.symm) _

end DimensionGrowth.Deligne
