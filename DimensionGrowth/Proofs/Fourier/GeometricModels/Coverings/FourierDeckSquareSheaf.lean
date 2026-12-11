/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteDerivedDeck
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteStalkDeck
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportFunctoriality.DirectImageCompCoherence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtfPullback
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtfPullback
import all DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFrobeniusModuleExt

/-! Identify base change in a deck square with the geometric map used
on finite direct images, on actual étale neighbourhoods. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleSiteComparison
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (π : X ⟶ Y) (d : X ≅ X) (hd : d.hom ≫ π = π)
local notation "w" => hd.trans (Category.comp_id π).symm
local notation "m" => d.hom ≫ π
local notation "B" f:arg => smallEtaleBaseChange f
local notation "D" => openSite d.hom
local notation "adjS" => restrictionSiteAdjunction d.hom d (Iso.refl _)
local notation "C₁" => smallEtaleBaseChangeComp' d.hom π (m) rfl
local notation "C₂" => smallEtaleBaseChangeComp' π (𝟙 Y) (m) (w)
local notation "IdS" => smallEtaleBaseChangeId Y

private theorem deckCounitLeft (W : X.Etale) :
    ((adjS).counit.app W).left = pullback.fst W.hom d.hom := by
  change (𝟙 _ ≫ pullback.fst W.hom d.hom) = _
  rw [Category.id_comp]

/-- The morphism of neighbourhoods in the mate of a deck square agrees
with the geometric translation, including base change by the identity. -/
theorem deckBaseChange_neighbourhood (U : Y.Etale) :
    (D).map ((C₂).inv.app U ≫ (C₁).hom.app U) ≫ (adjS).counit.app ((B π).obj U) =
      (D).map ((B π).map ((IdS).hom.app U)) ≫ (deckNeighbourhood π d hd U).hom := by
  apply smallEtaleBaseChange_hom_ext π
  let F := pullback.fst U.hom (m)
  let f₁ := pullback.fst ((B π).obj U).hom d.hom
  let f₂ := pullback.fst U.hom π
  let z₁ := pullback.fst ((B (𝟙 Y)).obj U).hom π
  let z₂ := pullback.fst U.hom (𝟙 Y)
  have h₁ : ((C₁).hom.app U).left ≫ f₁ ≫ f₂ = F := smallEtaleBaseChangeComp'_fst_fst d.hom π (m) rfl U
  have h₂ : ((C₂).hom.app U).left ≫ z₁ ≫ z₂ = F := smallEtaleBaseChangeComp'_fst_fst π (𝟙 Y) (m) (w) U
  have h₃ : ((C₂).inv.app U).left ≫ F = z₁ ≫ z₂ := by
    rw [← h₂,← Category.assoc]
    change (((C₂).inv.app U ≫ (C₂).hom.app U).left) ≫ _ = _
    rw [(C₂).inv_hom_id_app]
    exact Category.id_comp _
  have h₄ : ((B π).map ((IdS).hom.app U)).left ≫ f₂ = z₁ ≫ z₂ :=
    smallEtaleBaseChange_map_left_fst π ((IdS).hom.app U)
  change (((C₂).inv.app U).left ≫ ((C₁).hom.app U).left ≫ ((adjS).counit.app _).left) ≫ f₂ =
    (((B π).map ((IdS).hom.app U)).left ≫ (deckNeighbourhood π d hd U).hom.left) ≫ f₂
  have h₅ : (deckNeighbourhood π d hd U).hom.left ≫ f₂ = f₂ := deckNeighbourhood_fst π d hd U
  simp only [Category.assoc,deckCounitLeft,h₅]
  exact (congrArg (((C₂).inv.app U).left ≫ ·) h₁).trans (h₃.trans h₄.symm)

variable (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{1} Λ
local notation "F" => Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ π
local notation "G" => Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ (𝟙 Y)
local notation "idF" => etaleModuleDirectImageIdIso.{0,0} Λ Y
local notation "R" => isoRestriction d (M)
local notation "ρ" => moduleRestrictionIso Λ d.hom d (Iso.refl _)
local notation "adR" => (adjS).sheafPushforwardContinuous (E := M) X.smallEtaleTopology X.smallEtaleTopology
local notation "adI" => Adjunction.id.ofNatIsoRight (idF).symm
local notation "S" => smallEtaleDirectImageSquare π (𝟙 Y) d.hom π (w) (M)
local notation "dc" => directImageDeckComparison π d hd (M)

private theorem geometricDeckMate (H : EtaleModules.{0,0} Λ X) :
    ((mateEquiv (adR) (adI)).symm (S)).app H = (dc).hom.app H := by
  apply ((adI).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  trans (F).map ((adR).unit.app H) ≫ (S).app ((R).obj H)
  · exact (unit_mateEquiv_symm (adR) (adI) (S) H).symm
  have nat := (idF).inv.naturality ((dc).hom.app H)
  change (dc).hom.app H ≫ (idF).inv.app _ = (idF).inv.app _ ≫ (G).map ((dc).hom.app H) at nat
  change _ = (𝟙 _ ≫ (idF).inv.app _) ≫ (G).map ((dc).hom.app H)
  rw [Category.id_comp,← nat]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let W := (B π).obj U.unop
  let k := (adjS).counit.app W
  have unitS : ((adR).unit.app H).hom.app (op W) = H.obj.map k.op := by
    simp [Adjunction.sheafPushforwardContinuous,k]
  change ((adR).unit.app H).hom.app (op W) ≫ ((S).app ((R).obj H)).hom.app U =
    ((dc).hom.app H).hom.app U ≫ ((idF).inv.app _).hom.app U
  rw [unitS,directImageDeckComparison_app]
  change H.obj.map k.op ≫ ((((smallEtalePushforwardComp' d.hom π (m) rfl (M)).hom.app ((R).obj H)).hom.app U) ≫
      (((smallEtalePushforwardComp' π (𝟙 Y) (m) (w) (M)).inv.app ((R).obj H)).hom.app U)) = _
  simp only [smallEtalePushforwardComp',Functor.sheafPushforwardContinuousComp'_hom_app_hom_app,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app,etaleModuleDirectImageIdIso,
    Functor.sheafPushforwardContinuousId'_inv_app_hom_app]
  change H.obj.map k.op ≫ (H.obj.map ((D).map ((C₁).hom.app U.unop)).op ≫ H.obj.map ((D).map ((C₂).inv.app U.unop)).op) =
    H.obj.map (deckNeighbourhood π d hd U.unop).hom.op ≫ H.obj.map ((D).map ((B π).map ((IdS).hom.app U.unop))).op
  rw [← H.obj.map_comp,← H.obj.map_comp,← H.obj.map_comp]
  apply H.obj.congr_map
  apply Quiver.Hom.unop_inj
  have t := deckBaseChange_neighbourhood π d hd U.unop
  change ((D).map ((C₂).inv.app U.unop) ≫ (D).map ((C₁).hom.app U.unop)) ≫ k = _
  rw [← (D).map_comp]
  exact t

/-- The ordinary base change arrow for a deck square is the original
geometric translation under the identity and restriction comparisons. -/
theorem deckBaseChange_sheaf (H : EtaleModules.{0,0} Λ X) :
    (etaleModuleBaseChangeGeneral.{0,0} Λ π (𝟙 Y) d.hom π (w)).app H =
      (etaleModuleInverseImageIdIso.{0,0} Λ Y).hom.app ((F).obj H) ≫
        (dc).hom.app H ≫ (F).map ((ρ).inv.app H) := by
  have eq := Stacks.CategoryTheory.mateEquiv_symm_app_eq_leftAdjointUniq
    (etaleModuleInverseImageAdj.{0,0} Λ d.hom) (adR)
    (etaleModuleInverseImageAdj.{0,0} Λ (𝟙 Y)) (adI) (S) H
  rw [geometricDeckMate π d hd Λ H] at eq
  unfold etaleModuleInverseImageIdIso moduleRestrictionIso
  exact eq

end DimensionGrowth.Fourier
