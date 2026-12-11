/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseBoundaryLift
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFrobeniusModuleExt

/-! The lifted coefficient descent of the inverse phase translation is
the ordinary pullback comparison for the constant rank-one module. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections EtaleSiteComparison
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits Deligne.smallEtaleModuleLift_preservesSheafification
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ]
local notation "U" => ModuleCat.uliftFunctor.{1,0} Λ
local notation "M₀" => ModuleCat.{0} Λ
local notation "M₁" => ModuleCat.{1} Λ
local notation "L" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (U)
local notation "c" S:arg N:arg => (constantCommuteCompose (Scheme.smallEtaleTopology S) (U)).app N

private theorem lift_constant_section (S : Scheme.{0}) (N : M₀) (V : S.Etaleᵒᵖ) :
    (toSheafify S.smallEtaleTopology ((Functor.const S.Etaleᵒᵖ).obj ((U).obj N))).app V ≫
      (c S N).inv.hom.app V =
    (U).map ((toSheafify S.smallEtaleTopology ((Functor.const S.Etaleᵒᵖ).obj N)).app V) := by
  let J := S.smallEtaleTopology
  let P := (Functor.const S.Etaleᵒᵖ).obj N
  let f := (Functor.constComp S.Etaleᵒᵖ N (U)).inv
  change _ ≫ (sheafifyMap J f).app V ≫ (sheafifyComposeIso J (U) P).hom.app V = _
  have h := NatTrans.congr_app (toSheafify_naturality J f) V
  have g := NatTrans.congr_app (sheafComposeIso_hom_fac J (U) P) V
  simp only [NatTrans.comp_app] at h g
  rw [← Category.assoc,← h,Category.assoc,g]
  exact Category.id_comp _

private theorem restrict_constant_section {X Y : Scheme.{0}} (d : X ≅ Y) (M : Type*) [Category* M]
    [HasWeakSheafify X.smallEtaleTopology M] [HasWeakSheafify Y.smallEtaleTopology M]
    (N : M) (V : X.Etaleᵒᵖ) :
    (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj N)).app V ≫
      (isoRestrictionConstant d M N).hom.app V =
    (toSheafify Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).obj N)).app ((openSite d.hom).op.obj V) :=
  NatTrans.congr_app (toSheafify_sheafifyLift _ _ _) V

/-- Raising the coefficient universe commutes with restriction of a
constant module along a scheme isomorphism. -/
theorem phaseCoefficientLift_restriction {X Y : Scheme.{0}} (d : X ≅ Y) (N : M₀) :
    (c X N).inv ≫ (L X).map (isoRestrictionConstant d (M₀) N) =
      isoRestrictionConstant d (M₁) ((U).obj N) ≫ (isoRestriction d (M₁)).map (c Y N).inv := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext X.smallEtaleTopology _ _ ((L X).obj ((isoRestriction d (M₀)).obj
    ((constantSheaf Y.smallEtaleTopology (M₀)).obj N))).property
  apply NatTrans.ext
  funext V
  change _ ≫ (c X N).inv.hom.app V ≫ (U).map ((isoRestrictionConstant d (M₀) N).hom.app V) =
    _ ≫ (isoRestrictionConstant d (M₁) ((U).obj N)).hom.app V ≫
      (c Y N).inv.hom.app ((openSite d.hom).op.obj V)
  rw [← Category.assoc,lift_constant_section,← Functor.map_comp,restrict_constant_section]
  symm
  rw [← Category.assoc,restrict_constant_section,lift_constant_section]

/-- The lifted inverse restriction on a constant module agrees with the
constant-sheaf inverse image along the same scheme isomorphism. -/
theorem phaseCoefficientLift_inverseImage {X Y : Scheme.{0}} (d : X ≅ Y) (N : M₀) :
    let ρ := moduleRestrictionIso Λ d.hom d (Iso.refl _)
    let P := etaleModuleInverseImage.{0,0} Λ d.hom
    ρ.hom.app ((L Y).obj ((constantSheaf Y.smallEtaleTopology (M₀)).obj N)) ≫
        (L X).map (inv (isoRestrictionConstant d (M₀) N)) ≫ (c X N).hom =
      P.map (c Y N).hom ≫ (etaleModuleInverseImageConstantIso Λ d.hom).hom.app ((U).obj N) := by
  let ρ := moduleRestrictionIso Λ d.hom d (Iso.refl _)
  let P := etaleModuleInverseImage.{0,0} Λ d.hom
  let J := isoRestriction d (M₁)
  let A := asIso (isoRestrictionConstant d (M₀) N)
  let B := asIso (isoRestrictionConstant d (M₁) ((U).obj N))
  let C := (etaleModuleInverseImageConstantIso Λ d.hom).app ((U).obj N)
  have h := phaseCoefficientLift_restriction Λ d N
  have e : ((L X).mapIso A).inv ≫ (c X N).hom = (J.mapIso (c Y N)).hom ≫ B.inv := by
    have invEq : (c X N).symm ≪≫ (L X).mapIso A = B ≪≫ (J.mapIso (c Y N)).symm := Iso.ext h
    exact congrArg Iso.inv invEq
  have b := moduleRestrictionIso_constant Λ d.hom d (Iso.refl _) ((U).obj N)
  have b' : ρ.hom.app _ ≫ B.inv = C.hom := by
    apply (cancel_epi C.inv).mp
    rw [← Category.assoc,b]
    exact B.hom_inv_id.trans C.inv_hom_id.symm
  change ρ.hom.app _ ≫ ((L X).mapIso A).inv ≫ (c X N).hom = P.map (c Y N).hom ≫ C.hom
  rw [e,← Category.assoc]
  have nat := ρ.hom.naturality (c Y N).hom
  exact (congrArg (· ≫ B.inv) nat.symm).trans ((Category.assoc _ _ _).trans (congrArg (P.map (c Y N).hom ≫ ·) b'))


/-- The same coefficient square on sheaves placed in degree zero. -/
theorem phaseCoefficientLift_derived {X Y : Scheme.{0}} (d : X ≅ Y) (N : M₀) :
    let sX := DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ X) 0
    let sY := DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ Y) 0
    let F := etaleModuleInverseImage.{0,0} Λ d.hom
    let D := F.mapDerivedCategorySingleFunctor 0
    let ρ := moduleRestrictionIso Λ d.hom d (Iso.refl _)
    let v := (L X).map (inv (isoRestrictionConstant d (M₀) N))
    let e := (etaleModuleInverseImageConstantIso.{0,0} Λ d.hom).hom.app ((U).obj N)
    (D.hom.app _ ≫ sX.map (ρ.hom.app _ ≫ v)) ≫ sX.map (c X N).hom =
      F.mapDerivedCategory.map (sY.map (c Y N).hom) ≫ D.hom.app _ ≫ sX.map e := by
  intro sX sY F D ρ v e
  have h := phaseCoefficientLift_inverseImage Λ d N
  change ρ.hom.app _ ≫ v ≫ (c X N).hom = F.map (c Y N).hom ≫ e at h
  have nat := D.hom.naturality (c Y N).hom
  change F.mapDerivedCategory.map (sY.map _) ≫ D.hom.app _ =
    D.hom.app _ ≫ sX.map (F.map (c Y N).hom) at nat
  rw [Category.assoc,← sX.map_comp,Category.assoc,h,sX.map_comp,← Category.assoc,← nat,Category.assoc]


/-- For the rank-one module the resulting degree-zero morphism is the
standard derived pullback of the constant coefficient object. -/
theorem phaseCoefficientLift_derivedUnit {X Y : Scheme.{0}} (d : X ≅ Y) :
    let sX := DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ X) 0
    let sY := DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ Y) 0
    let N := ModuleCat.of Λ Λ
    let F := etaleModuleInverseImage.{0,0} Λ d.hom
    let ρ := moduleRestrictionIso Λ d.hom d (Iso.refl _)
    let v := (L X).map (inv (isoRestrictionConstant d (M₀) N))
    ((F.mapDerivedCategorySingleFunctor 0).hom.app _ ≫ sX.map (ρ.hom.app _ ≫ v)) ≫
        sX.map (c X N).hom =
      F.mapDerivedCategory.map (sY.map (c Y N).hom) ≫
        (etaleDerivedInverseImageSingleConstantIso Λ d.hom).hom := by
  exact phaseCoefficientLift_derived Λ d (ModuleCat.of Λ Λ)

end DimensionGrowth.Fourier
