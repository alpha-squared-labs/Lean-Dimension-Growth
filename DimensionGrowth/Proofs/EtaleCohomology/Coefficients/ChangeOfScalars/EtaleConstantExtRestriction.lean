/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedSectionResolutions
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCorepresentedExtPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleConstantSectionsPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedSectionsExactTarget
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoefficientExt

/-! Restriction of constant-source Ext on the original small étale sites. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry
open ModuleSheafCohomology Stacks.Cohomology.ModuleComparison
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u₀ u₁
variable {A : Type u₀} [Category.{v} A] [Abelian A] [HasExt.{v} A] [EnoughInjectives A]
  {B : Type u₁} [Category.{v} B] [Abelian B] [HasExt.{v} B] [EnoughInjectives B]
  (P : B ⥤ A) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (H : B ⥤ AddCommGrpCat.{v}) (G : A ⥤ AddCommGrpCat.{v}) [H.Additive] [G.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteLimits G]
  {Y : B} {X : A} (a : H ≅ preadditiveCoyoneda.obj (op Y)) (d : G ≅ preadditiveCoyoneda.obj (op X))
  (b : X ⟶ P.obj Y) (r : H ⟶ P ⋙ G)
  (hr : ∀ (W : B) (t : Y ⟶ W), d.inv.app (P.obj W) (b ≫ P.map t) = r.app W (a.inv.app W t))

include hr in
/-- Pullback on Ext out of corepresenting objects is the derived comparison
of the ordinary maps in every degree. -/
theorem corepresentedExt_pullback (Z : B) (q : ℕ) :
    (extMapComp P b q).app Z ≫ (extFunctorObjIsoRightDerived G X d q).hom.app (P.obj Z) =
      (extFunctorObjIsoRightDerived H Y a q).hom.app Z ≫
        (deriveSquare (V := 𝟭 _) (U := P) (H.rightUnitor.hom ≫ r) q).app Z := by
  cases q with
  | zero =>
    rw [deriveSquare_on_sections_zero]
    exact corepresentedExt_pullback_zero P H G a d b r hr Z
  | succ n =>
    obtain ⟨φ,hφ⟩ := exists_mapResolutionComparison P (injectiveResolution Z) (injectiveResolution (P.obj Z))
    rw [deriveSquare_on_resolutions P H G r Z _ _ φ hφ]
    exact corepresentedExt_pullback_succ P H G a d b r hr Z n φ hφ

end DimensionGrowth.EtaleBaseChange.DerivedComparison

namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange EtaleBaseChange.DerivedComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasExt.standard
variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (i : Y ⟶ X)
local notation "M" => ModuleCat.{0} R
local notation "Sh" T:arg => Sheaf (Scheme.smallEtaleTopology T) M
local notation "C" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) M).obj (ModuleCat.of R R)
local notation "Γ" T:arg => (sheafSections (Scheme.smallEtaleTopology T) M).obj (op (baseObject T))
local notation "E" => forget₂ M AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1,0}
local notation "pb" => arithmeticPullback i M
local notation "b" => (arithmeticPullbackConstant M i (ModuleCat.of R R)).inv
local instance liftedSectionsPreservesFiniteLimits (W : Scheme.{0}) : PreservesFiniteLimits ((Γ W) ⋙ E) :=
  preservesFiniteLimits_of_natIso (sectionsConstantHom (R := R) W).symm
attribute [local instance] pullback_finiteLimits

/-- Before deriving, pull back the terminal section and read it in the
abelian group universe used by Ext. -/
def liftedOrdinarySectionsPullback : (Γ X) ⋙ E ⟶ (pb) ⋙ (Γ Y) ⋙ E :=
  Functor.whiskerRight (ordinarySectionsPullback i) E ≫ (Functor.associator _ _ _).hom

/-- On the original small étale sites the derived map on group-valued sections
is the actual pullback on Ext, including transport of the rank-one source. -/
theorem constantExt_pullback_liftedSections (F : Sh X) (q : ℕ) :
    (extMapComp (pb) b q).app F ≫
        (extFunctorObjIsoRightDerived ((Γ Y) ⋙ E) (C Y) (sectionsConstantHom Y) q).hom.app ((pb).obj F) =
      (extFunctorObjIsoRightDerived ((Γ X) ⋙ E) (C X) (sectionsConstantHom X) q).hom.app F ≫
        (deriveSquare (V := 𝟭 _) (U := pb) (((Γ X) ⋙ E).rightUnitor.hom ≫ liftedOrdinarySectionsPullback i) q).app F := by
  apply corepresentedExt_pullback
  intro W t
  exact congrArg ULift.up (corepresentedSections_pullback i W t)

private theorem comparison_comp {A : Type*} [Category* A] {X X' Y Y' Z : A}
    (ex : X ≅ X') (ey : Y ≅ Y') (u : X ⟶ Y) (v : X' ⟶ Y') (a : Z ⟶ X) {W : A}
    (c : Z ⟶ W) (d : W ⟶ Y) (h : ex.inv ≫ u = v ≫ ey.inv) (w : c ≫ d = a ≫ u) :
    c ≫ (d ≫ ey.hom) = (a ≫ ex.hom) ≫ v := by
  have h' := congrArg (fun k ↦ ex.hom ≫ k ≫ ey.hom) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h'
  rw [← Category.assoc, w, Category.assoc, h', Category.assoc]

/-- The ordinary cohomology pullback, derived from restriction of sections, agrees
with exact inverse image on Ext out of the rank-one constant module. -/
theorem constantModuleExt_sections_pullback (F : Sh X) (q : ℕ) (z : Ext.{1} (C X) F q) :
    constantModuleExt_sections Y ((pb).obj F) q
        ((Ext.mk₀ b).comp (z.mapExactFunctor (pb)) (zero_add q)) =
      derivedSectionsPullback i F q (constantModuleExt_sections X F q z) := by
  let ex := ((Γ X).rightDerivedCompIso E q).app F
  let ey := ((Γ Y).rightDerivedCompIso E q).app ((pb).obj F)
  let ax := (extFunctorObjIsoRightDerived ((Γ X) ⋙ E) (C X) (sectionsConstantHom X) q).hom.app F
  let ay := (extFunctorObjIsoRightDerived ((Γ Y) ⋙ E) (C Y) (sectionsConstantHom Y) q).hom.app ((pb).obj F)
  let c := (extMapComp (pb) b q).app F
  let u := (deriveSquare (V := 𝟭 _) (U := pb) (((Γ X) ⋙ E).rightUnitor.hom ≫ liftedOrdinarySectionsPullback i) q).app F
  let v := (E).map (derivedSectionsPullback i F q)
  have h : ex.inv ≫ u = v ≫ ey.inv := deriveSquare_exactTarget (Γ X) E (pb) (Γ Y) (ordinarySectionsPullback i) F q
  have w : c ≫ ay = ax ≫ u := constantExt_pullback_liftedSections i F q
  have hz := ConcreteCategory.congr_hom (comparison_comp ex ey u v ax c ay h w) z
  exact congrArg ULift.down hz

end DimensionGrowth.EtaleNearbyCycles
