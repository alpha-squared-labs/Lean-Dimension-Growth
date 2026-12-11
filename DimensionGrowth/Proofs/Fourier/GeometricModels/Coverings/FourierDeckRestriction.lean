/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleDescentTranspose
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystem

/-! The ordinary inverse-image descent of an automorphism over the base,
computed on étale neighbourhoods in the restriction model. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleSiteComparison EtaleCompactSections
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{1} Λ
local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "adj" f:arg => etaleModuleInverseImageAdj.{0,0} Λ f
local notation "B" f:arg => smallEtaleBaseChange f
local instance : HasLimitsOfSize.{0,0} M := hasLimitsOfSizeOfUnivLE _

private theorem compInvTranspose {V X S : Scheme.{0}} (f : V ⟶ X) (b : X ⟶ S)
    (fg : V ⟶ S) (h : f ≫ b = fg) (F : EtaleModules.{0,0} Λ S) :
    ((adj b).comp (adj f)).homEquiv F _
      ((etaleModuleInverseImageCompIso.{0,0} Λ f b).inv.app F ≫ eqToHom (congrArg (fun m => (P m).obj F) h)) =
    (adj fg).unit.app F ≫ (smallEtalePushforwardComp' f b fg h.symm (M)).inv.app _ := by
  subst fg
  let C := (adj b).comp (adj f)
  let u := Functor.sheafPushforwardContinuousComp' (smallEtaleBaseChangeComp f b).symm
    (M) S.smallEtaleTopology X.smallEtaleTopology V.smallEtaleTopology
  let A := adj (f ≫ b)
  have t := Adjunction.homEquiv_leftAdjointUniq_hom_app (C.ofNatIsoRight u) A F
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at t
  have g := (Iso.eq_comp_inv (u.app ((P (f ≫ b)).obj F))).2 t
  have s : smallEtalePushforwardComp' f b (f ≫ b) rfl (M) = u := by
    unfold smallEtalePushforwardComp' smallEtaleBaseChangeComp'
    simp only [eqToIso_refl,Iso.refl_trans]
    rfl
  rw [s]
  change C.homEquiv F _ ((A.leftAdjointUniq (C.ofNatIsoRight u)).inv.app F ≫ 𝟙 _) = _
  rw [Category.comp_id,Adjunction.leftAdjointUniq_inv_app]
  exact g

variable {X S : Scheme.{0}} (b : X ⟶ S) (d : X ≅ X) (hd : d.hom ≫ b = b)
local notation "e" => (Iso.refl (smallEtaleBaseChange d.hom))
local notation "ρ" => moduleRestrictionIso Λ d.hom d (e)

private theorem deckRestrictionSite (U : S.Etale) :
    moduleDeckSiteMap d.hom d (e) ((B b).obj U) ≫
        (deckNeighbourhood b d.symm (inv_over b d hd) U).hom =
      (smallEtaleBaseChangeComp' d.hom b b hd.symm).inv.app U := by
  let Z := (B b).obj U
  let u := moduleDeckSiteMap d.hom d (e) Z
  let v := (deckNeighbourhood b d.symm (inv_over b d hd) U).hom
  let s := (smallEtaleBaseChangeComp' d.hom b b hd.symm).app U
  apply smallEtaleBaseChange_hom_ext b
  have hv := deckNeighbourhood_fst b d.symm (inv_over b d hd) U
  have hu : u.left = pullback.fst Z.hom d.hom := (moduleDeckSiteMap_left d.hom d (e) Z).trans (Category.id_comp _)
  have hs := smallEtaleBaseChangeComp'_fst_fst d.hom b b hd.symm U
  have hsi : s.inv.left ≫ s.hom.left = 𝟙 _ := congrArg (fun x => x.left) s.inv_hom_id
  change (u.left ≫ v.left) ≫ pullback.fst U.hom b = s.inv.left ≫ pullback.fst U.hom b
  change v.left ≫ pullback.fst U.hom b = pullback.fst U.hom b at hv
  change s.hom.left ≫ pullback.fst Z.hom d.hom ≫ pullback.fst U.hom b = _ at hs
  rw [Category.assoc,hv,hu]
  symm
  calc s.inv.left ≫ pullback.fst U.hom b
      = s.inv.left ≫ s.hom.left ≫ pullback.fst Z.hom d.hom ≫ pullback.fst U.hom b := congrArg (s.inv.left ≫ ·) hs.symm
    _ = _ := by rw [← Category.assoc,hsi,Category.id_comp]

/-- Under the restriction isomorphism for a deck transformation, the
ordinary inverse-image composition descent is geometric deck descent. -/
theorem sheafDeckPullbackAt_eq_restriction (F : EtaleModules.{0,0} Λ S) :
    (sheafDeckPullbackAt Λ b d.hom hd F).hom =
      (ρ).hom.app _ ≫ (deckArithmeticIso b d hd (M)).hom.app F := by
  let C := (adj b).comp (adj d.hom)
  apply (C.homEquiv F _).injective
  have t := compInvTranspose Λ d.hom b b hd F
  change C.homEquiv F _ (sheafDeckPullbackAt Λ b d.hom hd F).hom = _ at t
  rw [t]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  have v := moduleArithmeticDescent_section Λ b d.hom d hd (e) F U.unop
  rw [deckRestrictionSite b d hd] at v
  refine Eq.trans ?_ v.symm
  change ((adj b).unit.app F).hom.app U ≫ (_ ≫ 𝟙 _) = _
  rw [Category.comp_id]
  rfl

end DimensionGrowth.Fourier
