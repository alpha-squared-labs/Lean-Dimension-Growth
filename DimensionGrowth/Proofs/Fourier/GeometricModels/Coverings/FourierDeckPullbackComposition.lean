/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.ProjectionFormulaBaseChange
public import StacksFrontier.RingTheory.Dualizing.MapDerivedCategoryCocycle

/-! Geometric descent of the input on a phase cover commutes with an
additional pullback from the punctured line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open Stacks.DerivedCategoryComparisons
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]
local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "c" f:arg g:arg => etaleModuleInverseImageCompIso.{0,0} Λ f g
local notation "C" f:arg g:arg => etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ f g
local notation "p" f:arg g:arg t:arg w:arg => (etaleModuleInverseImageCompIso'.{0,0} Λ f g t w).symm
local notation "aD" f:arg => etaleModuleInverseImageAdj.{0,0} Λ f
variable {U V W S : Scheme.{0}}
private theorem namedSheaf_refl (f : U ⟶ V) (g : V ⟶ W) :
    p f g (f ≫ g) rfl = (c f g).symm := by
  apply Iso.ext
  apply (conjugateEquiv (aD (f ≫ g)) ((aD g).comp (aD f))).injective
  change _ = (conjugateEquiv (aD (f ≫ g)) ((aD g).comp (aD f))) (c f g).inv
  rw [conjugateEquiv_etaleModuleInverseImageCompIso_inv_univ]
  exact Equiv.apply_symm_apply _ _

local notation "m" f:arg g:arg t:arg w:arg => Dualizing.mapDerivedCategoryCompNatIso
  (P g) (P f) (P t) (p f g t w)

private theorem namedSheaf_assoc (f : U ⟶ V) (g : V ⟶ W) (h : W ⟶ S)
    (fg : U ⟶ W) (wfg : fg = f ≫ g) (gh : V ⟶ S) (wgh : gh = g ≫ h)
    (t : U ⟶ S) (w₁ : t = fg ≫ h) (w₂ : t = f ≫ gh)
    (M : EtaleModules.{0,0} Λ S) :
    (P f).map ((p g h gh wgh).hom.app M) ≫ (p f gh t w₂).hom.app M =
      (p f g fg wfg).hom.app ((P h).obj M) ≫ (p fg h t w₁).hom.app M := by
  have pent := Adjunction.leftAdjointCompIso_assoc (aD h) (aD g) (aD f)
    (aD gh) (aD fg) (aD t)
    (smallEtalePushforwardComp' g h gh wgh (ModuleCat.{1} Λ))
    (smallEtalePushforwardComp' f g fg wfg (ModuleCat.{1} Λ))
    (smallEtalePushforwardComp' fg h t w₁ (ModuleCat.{1} Λ))
    (smallEtalePushforwardComp' f gh t w₂ (ModuleCat.{1} Λ))
  have push := smallEtalePushforwardComp'_assoc f g h fg wfg gh wgh t w₁ w₂ (ModuleCat.{1} Λ)
  have result := pent (by rw [push]; exact Iso.ext (by simp))
  have eq := congrArg (fun e => e.hom.app M) result
  simpa only [etaleModuleInverseImageCompIso', Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.id_comp] using eq.symm

private theorem namedDerived_refl (f : U ⟶ V) (g : V ⟶ W) :
    m f g (f ≫ g) rfl = (C f g).symm := by
  rw [namedSheaf_refl]
  apply Iso.ext
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso (EtaleModules.{0,0} Λ W) (ComplexShape.up ℤ))
  intro K
  rw [Dualizing.mapDerivedCategoryCompNatIso_hom_app_Q]
  simp only [etaleModuleDerivedInverseImageCompIsoUnconditional,Iso.symm_hom,Iso.trans_inv,
    NatTrans.comp_app,mapDerivedCategoryCompIso_inv_app_Q,mapDerivedCategoryIsoOfNatIso_inv_app_Q,
    Category.assoc,Iso.inv_hom_id_app_assoc]
  rfl


/-- The exact-functor comparison for a named composite is geometric pullback
composition followed by transport of the composite morphism. -/
theorem phaseNamedPullback_app (f : U ⟶ V) (g : V ⟶ W) (t : U ⟶ W)
    (w : t = f ≫ g) (K : DerivedCategory (EtaleModules.{0,0} Λ W)) :
    (m f g t w).hom.app K = (C f g).inv.app K ≫ eqToHom (congrArg (fun a => (D a).obj K) w.symm) := by
  subst t
  rw [namedDerived_refl,eqToHom_refl,Category.comp_id]
  rfl

/-- The geometric descent of a pulled-back input agrees under the
composition isomorphism with descent of the pullback along the full composite. -/
theorem deckPullbackAt_comp (g : U ⟶ V) (h : V ⟶ W) (d : U ⟶ U)
    (over : d ≫ g = g) (over' : d ≫ (g ≫ h) = g ≫ h)
    (K : DerivedCategory (EtaleModules.{0,0} Λ W)) :
    (deckPullbackAt Λ g d over ((D h).obj K)).hom ≫ (C g h).inv.app K =
      (D d).map ((C g h).inv.app K) ≫ (deckPullbackAt Λ (g ≫ h) d over' K).hom := by
  have eq := Dualizing.mapDerivedCategoryCompNatIso_cocycle (P h) (P g) (P d)
    (P (g ≫ h)) (P g) (P (g ≫ h)) (p g h (g ≫ h) rfl) (p d g g over.symm)
    (p d (g ≫ h) (g ≫ h) over'.symm) (p g h (g ≫ h) rfl)
    (namedSheaf_assoc Λ d g h g over.symm (g ≫ h) rfl (g ≫ h) rfl over'.symm) K
  simp only [phaseNamedPullback_app,eqToHom_refl,Category.comp_id] at eq
  exact eq.symm

end DimensionGrowth.Fourier
