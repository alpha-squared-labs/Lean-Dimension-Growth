/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierPullbackSquareComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckLerayAction
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryCompIsoOnHomotopyCategory
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.NatIsoSquare

/-! Identity normalization of derived inverse image along the base of the
finite projection and comparison at a named composite. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.DerivedCategoryComparisons
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
variable (Λ : Type) [CommRing Λ]
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "F" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "aD" f:arg => etaleModuleInverseImageAdj.{0,0} Λ f
local notation "D" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "p" f:arg g:arg t:arg w:arg => (etaleModuleInverseImageCompIso'.{0,0} Λ f g t w).symm
local notation "m" f:arg g:arg t:arg w:arg => (Functor.mapDerivedCategoryCompIsoOfIso (p f g t w)).symm
local notation "C" f:arg g:arg => etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ f g
local notation "iF" S:arg => etaleModuleDirectImageIdIso.{0,0} Λ S
local notation "iP" S:arg => etaleModuleInverseImageIdIso.{0,0} Λ S

private theorem twoLifts {A B C₀ : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [Category* B] [Abelian B] [HasDerivedCategory B] [Category* C₀] [Abelian C₀] [HasDerivedCategory C₀]
    (L : A ⥤ B) (R : B ⥤ C₀) (H : A ⥤ C₀) [L.Additive] [R.Additive] [H.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (e : L ⋙ R ≅ H) :
    (Functor.mapDerivedCategoryCompIsoOfIso e).symm = Dualizing.mapDerivedCategoryCompNatIso L R H e := by
  trans Functor.mapDerivedCategoryCompIsoOfCompIso e
  · apply Iso.ext
    apply Localization.natTrans_ext DerivedCategory.Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    intro V
    exact (Functor.mapDerivedCategoryCompIsoOfIso_inv_app e V).trans (Functor.mapDerivedCategoryCompIso_hom_app_Qh e V).symm
  · apply Iso.ext
    apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    intro V
    rw [Functor.mapDerivedCategoryCompIso_hom_app_Q, Dualizing.mapDerivedCategoryCompNatIso_hom_app_Q]

/-- The homotopy-category comparison used in the mate has the geometric
composition map on every input, with transport to its named composite. -/
theorem phaseMatePullback_app {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : X ⟶ Z)
    (w : t = f ≫ g) (K : DerivedCategory (sh Z)) :
    (m f g t w).hom.app K = (C f g).inv.app K ≫ eqToHom (congrArg (fun a => (D a).obj K) w.symm) := by
  rw [twoLifts]
  exact phaseNamedPullback_app Λ f g t w K

private theorem sheafId (Y : Scheme.{0}) :
    Adjunction.leftAdjointIdIso (aD (𝟙 Y)) (iF Y) = iP Y := by
  apply Iso.ext
  apply (conjugateEquiv Adjunction.id (aD (𝟙 Y))).injective
  rw [Adjunction.conjugateEquiv_leftAdjointIdIso_hom]
  exact (Stacks.Mates.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom (aD (𝟙 Y)) Adjunction.id (iF Y).symm).symm

private theorem sheafRightUnit {X Y : Scheme.{0}} (f : X ⟶ Y) (M : sh Y) :
    (p f (𝟙 Y) f (Category.comp_id f).symm).hom.app M = (P f).map ((iP Y).hom.app M) := by
  have eq := Adjunction.leftAdjointCompIso_id_comp (aD (𝟙 Y)) (aD f)
    (smallEtalePushforwardComp' f (𝟙 Y) f (Category.comp_id f).symm (ModuleCat.{1} Λ)) (iF Y) (by
      apply Iso.ext
      apply NatTrans.ext
      funext N
      exact (deckDirectImage_rightUnit Λ f N).trans (Category.comp_id _).symm)
  rw [sheafId] at eq
  have h := congrArg (fun e => e.hom.app M) eq
  apply Eq.trans _ (Category.comp_id _)
  simpa only [Iso.trans_hom,NatTrans.comp_app,Functor.isoWhiskerRight_hom,Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app,etaleModuleInverseImageCompIso',Iso.symm_hom,Iso.symm_inv] using h

private theorem derivedId (Y : Scheme.{0}) :
    Dualizing.mapDerivedCategoryIdNatIso (P (𝟙 Y)) (iP Y) = deckDerivedId Λ Y := by
  apply Iso.ext
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso (sh Y) (ComplexShape.up ℤ))
  intro V
  apply (cancel_epi ((P (𝟙 Y)).mapDerivedCategoryFactors.inv.app V)).mp
  rw [deckDerivedId_factors,Dualizing.mapDerivedCategoryIdNatIso_hom_app_Q,Iso.inv_hom_id_app_assoc]
  rfl

/-- Composition with the identity of the base agrees with pulling back
the canonical identity comparison on the base. -/
theorem phaseMatePullback_rightUnit {X Y : Scheme.{0}} (f : X ⟶ Y) (K : DerivedCategory (sh Y)) :
    (m f (𝟙 Y) f (Category.comp_id f).symm).hom.app K = (D f).map ((deckDerivedId Λ Y).hom.app K) := by
  rw [twoLifts,← derivedId]
  exact Dualizing.mapDerivedCategoryCompNatIso_hom_app_of_unit' (P (𝟙 Y)) (P f) (iP Y) _ (sheafRightUnit Λ f) K
end DimensionGrowth.Fourier
