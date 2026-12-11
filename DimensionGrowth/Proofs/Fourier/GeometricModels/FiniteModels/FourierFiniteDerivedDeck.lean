/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactDeckAction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckRestriction
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseFiniteProjection
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseFiniteProjection

/-! The geometric action on the actual finite derived direct image, computed
on its cohomology and on an individual coefficient sheaf. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleSiteComparison
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits comp_preservesFiniteLimits comp_preservesFiniteColimits
variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{0}} (π : X ⟶ Y) [IsFinite π] (d : X ≅ X) (hd : d.hom ≫ π = π)
local notation "M" => ModuleCat.{1} Λ
local notation "P" => etaleModuleInverseImage.{0,0} Λ d.hom
local notation "F" => Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ π
local notation "RG" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ π
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "ρ" => moduleRestrictionIso Λ d.hom d (Iso.refl _)
local notation "dc" => directImageDeckComparison π d hd (M)
local notation "geom" => (dc) ≪≫ Functor.isoWhiskerRight (ρ).symm (F)
local notation "c" => finiteDerivedDirectImageIso Λ π
local notation "H" S:arg n:arg => DerivedCategory.homologyFunctor (sh S) n
local notation "s" S:arg n:arg => DerivedCategory.singleFunctor (sh S) n

/-- Act on the finite derived direct image by the geometric covering
transformation and the supplied descent on the upstairs derived object. -/
def finiteDerivedDeckAction (A : DerivedCategory (sh X)) (u : (P).mapDerivedCategory.obj A ⟶ A) :
    (RG).obj A ⟶ (RG).obj A := derivedDirectImageDeckAction (P) (F) (geom) (c) A u

/-- Before or after taking cohomology, the action gives the same
geometric deck map on the ordinary finite direct image. -/
theorem finiteDerivedDeckAction_cohomology (A : DerivedCategory (sh X)) (u : (P).mapDerivedCategory.obj A ⟶ A) (n : ℤ) :
    let cmp := (H Y n).mapIso ((c).app A) ≪≫ ((F).mapDerivedCategoryHomologyFunctorIso n).app A
    (H Y n).map (finiteDerivedDeckAction Λ π d hd A u) ≫ cmp.hom =
      cmp.hom ≫ (dc).hom.app ((H X n).obj A) ≫ (F).map
        ((ρ).inv.app ((H X n).obj A) ≫ ((P).mapDerivedCategoryHomologyFunctorIso n).inv.app A ≫ (H X n).map u) := by
  have eq := derivedDirectImageDeckAction_cohomology (P) (F) (geom) (c) A u n
  dsimp only at eq ⊢
  rw [finiteDerivedDeckAction,eq]
  simp only [Iso.trans_hom,NatTrans.comp_app,Functor.isoWhiskerRight_hom,Functor.whiskerRight_app,Iso.symm_hom,
    Functor.map_comp,Category.assoc]

/-- For sheaves placed in one degree, the action is exactly the single
complex of the original deck map computed by restriction to the isomorphism. -/
theorem finiteDerivedDeckAction_single (A : sh X) (v : (isoRestriction d (M)).obj A ⟶ A) (n : ℤ) :
    let u := ((P).mapDerivedCategorySingleFunctor n).hom.app A ≫ (s X n).map ((ρ).hom.app A ≫ v)
    let cmp := (finiteDerivedDirectImageSingleIso Λ π n).app A
    finiteDerivedDeckAction Λ π d hd ((s X n).obj A) u ≫ cmp.hom =
      cmp.hom ≫ (s Y n).map ((dc).hom.app A ≫ (F).map v) := by
  have eq := derivedDirectImageDeckAction_single (P) (F) (geom) (c) A ((ρ).hom.app A ≫ v) n
  dsimp only at eq ⊢
  unfold finiteDerivedDirectImageSingleIso finiteDerivedDeckAction
  apply eq.trans
  apply congrArg (_ ≫ ·)
  apply (s Y n).congr_map
  change ((dc).hom.app A ≫ (F).map ((ρ).inv.app A)) ≫ (F).map ((ρ).hom.app A ≫ v) = _
  rw [Category.assoc,← (F).map_comp,(ρ).inv_hom_id_app_assoc]

end DimensionGrowth.Fourier
