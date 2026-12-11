/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksCoverCohomology
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleGlobalSectionsUnit

/-! The coefficient map from the constant integer sheaf to the underlying
abelian sheaf of the constant ring. A scheme isomorphism takes its generator
to the same section on each transformed étale neighbourhood. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections Stacks.Cohomology.GlobalSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (S : Scheme.{0}) (R : Type) [CommRing R]
local notation "J" => S.smallEtaleTopology
local notation "Ab₁" => AddCommGrpCat.{1}
local notation "Z₁" => AddCommGrpCat.of (ULift.{1} ℤ)
local notation "D" => forget₂ (ModuleCat.{1} R) Ab₁
local notation "R₁" => ModuleCat.of R (ULift.{1} R)

local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology Ab₁ :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _

/-- The homomorphism from the lifted integers determined by the ring unit. -/
def integerToModuleUnit : Z₁ ⟶ (D).obj R₁ :=
  AddCommGrpCat.ofHom ((zmultiplesHom (ULift.{1} R) 1).comp AddEquiv.ulift.toAddMonoidHom)

private def generatorSections : (Functor.const S.Etaleᵒᵖ).obj Z₁ ⟶
    ((sheafCompose (J) (D)).obj (constantModuleSheaf R (J))).obj where
  app V := integerToModuleUnit R ≫ (D).map ((toSheafify (J) ((Functor.const S.Etaleᵒᵖ).obj R₁)).app V)
  naturality V W g := by
    have h := (toSheafify (J) ((Functor.const S.Etaleᵒᵖ).obj R₁)).naturality g
    simp only [Functor.const_obj_map] at h
    change 𝟙 _ ≫ _ = (_ ≫ _) ≫ (D).map _
    rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
    exact congrArg (fun u ↦ integerToModuleUnit R ≫ (D).map u) h

/-- The unit of the coefficient ring as a morphism from the constant integer sheaf. -/
@[no_expose] def moduleConstantGenerator :
    (constantSheaf (J) Ab₁).obj Z₁ ⟶ (sheafCompose (J) (D)).obj (constantModuleSheaf R (J)) :=
  ⟨sheafifyLift (J) (generatorSections S R)
    ((sheafCompose (J) (D)).obj (constantModuleSheaf R (J))).property⟩

theorem moduleConstantGenerator_section (V : S.Etaleᵒᵖ) :
    (toSheafify (J) ((Functor.const S.Etaleᵒᵖ).obj Z₁)).app V ≫
      (moduleConstantGenerator S R).hom.app V =
    integerToModuleUnit R ≫ (D).map ((toSheafify (J) ((Functor.const S.Etaleᵒᵖ).obj R₁)).app V) :=
  NatTrans.congr_app (toSheafify_sheafifyLift (J) (generatorSections S R)
    ((sheafCompose (J) (D)).obj (constantModuleSheaf R (J))).property) V

variable {X Y : Scheme.{0}} (a : X ≅ Y)

private theorem restrictionConstantSection (M : Type*) [Category* M]
    [HasWeakSheafify X.smallEtaleTopology M] [HasWeakSheafify Y.smallEtaleTopology M]
    (N : M) (V : X.Etaleᵒᵖ) :
    (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj N)).app V ≫
      (isoRestrictionConstant a M N).hom.app V =
    (toSheafify Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).obj N)).app
      ((openSite a.hom).op.obj V) :=
  NatTrans.congr_app (toSheafify_sheafifyLift _ _ _) V

/-- Restriction along a scheme isomorphism commutes with the coefficient unit,
including its two maps on the constant sheaves. -/
theorem moduleConstantGenerator_restriction :
    moduleConstantGenerator X R ≫ (sheafCompose X.smallEtaleTopology (D)).map
      (isoRestrictionConstant a (ModuleCat.{1} R) R₁) =
    isoRestrictionConstant a Ab₁ Z₁ ≫ (isoRestriction a Ab₁).map (moduleConstantGenerator Y R) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext X.smallEtaleTopology _ _ ((sheafCompose X.smallEtaleTopology (D)).obj
    ((isoRestriction a (ModuleCat.{1} R)).obj (constantModuleSheaf R Y.smallEtaleTopology))).property
  apply NatTrans.ext
  funext V
  change _ ≫ (moduleConstantGenerator X R).hom.app V ≫
    (D).map ((isoRestrictionConstant a (ModuleCat.{1} R) R₁).hom.app V) =
    _ ≫ (isoRestrictionConstant a Ab₁ Z₁).hom.app V ≫
      (moduleConstantGenerator Y R).hom.app ((openSite a.hom).op.obj V)
  rw [← Category.assoc, moduleConstantGenerator_section, Category.assoc, ← Functor.map_comp,
    restrictionConstantSection, ← Category.assoc, restrictionConstantSection, moduleConstantGenerator_section]

end DimensionGrowth.EtaleSiteComparison
