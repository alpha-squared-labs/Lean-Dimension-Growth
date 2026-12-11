/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckPullbackUnit

/-! The input factor in the tensor projection carries geometric descent. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
  RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
variable (Λ : Type) [CommRing Λ] {X Y U : Scheme.{0}} (π : X ⟶ Y) (d : X ⟶ X) (hd : d ≫ π = π)
local notation "P" t:arg => etaleModuleDerivedInverseImage.{0,0} Λ t
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "w" => hd.trans (Category.comp_id π).symm
local notation "σ" => etaleModuleDerivedInverseImageSquareIso Λ π (𝟙 Y) π d (w)
local notation "i" => deckDerivedId Λ Y
local notation "γ" => phasePullbackAdjunctionIso Λ π
local notation "m" f:arg g:arg t:arg w₀:arg => (Functor.mapDerivedCategoryCompIsoOfIso
  (etaleModuleInverseImageCompIso'.{0,0} Λ f g t w₀).symm).symm

/-- The input factor of the tensor projection before any finite direct image. -/
def deckProjectionInputDescent (K : DerivedCategory (sh Y)) :
    (P d).obj ((P π).obj K) ⟶ (P π).obj K :=
  (σ).inv.app K ≫ (P π).map ((i).hom.app K)

private theorem normalize {C : Type*} [Category* C] {A B T : C}
    (s : A ≅ B) (j : A ≅ A) (k : T ≅ T) (k' : B ≅ B) (u : A ≅ T) (v : B ≅ T)
    (square : s.hom = j.hom ≫ u.hom ≫ v.inv ≫ k'.inv)
    (nat : u.hom ≫ k.hom = j.hom ≫ u.hom) :
    (s.inv ≫ u.hom) ≫ k.hom = k'.hom ≫ v.hom := by
  apply (cancel_epi s.hom).mp
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [nat,square]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]

/-- The projection formula's second-factor descent is the geometric descent
of the pulled-back input, conjugated by a comparison independent of the deck map. -/
theorem deckProjectionInput_geometric (K : DerivedCategory (sh Y)) :
    deckProjectionInputDescent Λ π d hd K ≫ (γ).hom.app K =
      (P d).map ((γ).hom.app K) ≫ (deckPullbackAt Λ π d hd K).hom := by
  let u := (m π (𝟙 Y) π (Category.comp_id π).symm).app K
  let v := (m d π π hd.symm).app K
  have hu : u.hom = (P π).map ((i).hom.app K) := phaseMatePullback_rightUnit Λ π K
  have hv : v.hom = (deckPullbackAt Λ π d hd K).hom := phaseMatePullback_app Λ d π π hd.symm K
  have hj := (γ).hom.naturality ((i).hom.app K)
  have square := phasePullbackSquare_coordinates Λ π (𝟙 Y) π d π hd.symm (Category.comp_id π).symm K
  have result := normalize ((σ).app K) ((γ).app ((P (𝟙 Y)).obj K)) ((γ).app K)
    ((P d).mapIso ((γ).app K)) u v
    (by simpa only [u,v,Iso.symm_inv,Iso.trans_hom,NatTrans.comp_app,Iso.symm_hom,Functor.mapIso_inv,Iso.app_inv,Iso.app_hom,Category.assoc] using square)
    (by rw [hu]; exact hj)
  change ((σ).inv.app K ≫ (P π).map ((i).hom.app K)) ≫ _ = _
  simpa only [Iso.app_inv,Functor.mapIso_hom,Iso.app_hom,hu,hv] using result

/-- The translation-independent comparison of the input tensor factor
with pullback directly from the punctured line. -/
def deckProjectionInputIso (h : Y ⟶ U) (K : DerivedCategory (sh U)) :
    (P π).obj ((P h).obj K) ≅ (P (π ≫ h)).obj K :=
  (γ).app _ ≪≫ ((etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ π h).app K).symm

/-- On an input from a further base the actual projection descent
intertwines the Cartesian action via a single isomorphism for all translations. -/
theorem deckProjectionInput_comp (h : Y ⟶ U) (hover : d ≫ (π ≫ h) = π ≫ h) (K : DerivedCategory (sh U)) :
    deckProjectionInputDescent Λ π d hd ((P h).obj K) ≫ (deckProjectionInputIso Λ π h K).hom =
      (P d).map (deckProjectionInputIso Λ π h K).hom ≫ (deckPullbackAt Λ (π ≫ h) d hover K).hom := by
  simp only [deckProjectionInputIso,Iso.trans_hom,Iso.symm_hom,Iso.app_hom,Iso.app_inv,Functor.map_comp]
  rw [← Category.assoc,deckProjectionInput_geometric,Category.assoc,deckPullbackAt_comp Λ π h d hd hover K,Category.assoc]
end DimensionGrowth.Fourier
