/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSingleShiftPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericAdjunctionRestriction
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleConstantExtRestriction
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyHypercohomologyRestriction
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleSpecialFibreHypercohomology

/-! Ordinary cohomology and the source-shift convention for nearby-cycle restriction. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedCategory HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard HasExt.standard
variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (i : Y ⟶ X)
local notation "M" => ModuleCat.{0} R
local notation "Sh" T:arg => Sheaf (Scheme.smallEtaleTopology T) M
local notation "C" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) M).obj (ModuleCat.of R R)
local notation "P" => arithmeticPullback i M
local notation "b" => (arithmeticPullbackConstant M i (ModuleCat.of R R)).inv
local notation "S" T:arg n:arg => singleFunctor (Sh T) n
local notation "e" T:arg q:arg => ((singleFunctors (Sh T)).shiftIso (q : ℤ) 0 (q : ℤ) (add_zero _))
attribute [local instance] pullback_finiteLimits

private theorem specialToExt_hom (Z : Scheme.{0}) (G : Sh Z) (q : ℕ)
    (h : (S Z (q:ℤ)).obj (C Z) ⟶ (S Z 0).obj G) :
    (specialToExt Z q G h).hom = (e Z q).inv.app (C Z) ≫ h⟦(q : ℤ)⟧' := by
  have hh : (specialToExt Z q G h).hom = shiftSource Z q G h := Ext.homAddEquiv.apply_symm_apply _
  rw [hh]
  change (e Z q).inv.app (C Z) ≫ h⟦(q : ℤ)⟧' ≫ 𝟙 _ = _
  rw [Category.comp_id]

private theorem hyperRestriction_single (F : Sh X) (q : ℕ)
    (h : (S X (q:ℤ)).obj (C X) ⟶ (S X 0).obj F) :
    hypercohomologyRestriction i q _ h ≫ Q.map ((singleMapHomologicalComplex (P) (.up ℤ) 0).hom.app F) =
      (S Y (q:ℤ)).map b ≫ ((P).mapDerivedCategorySingleFunctor q).inv.app (C X) ≫
        (P).mapDerivedCategory.map h ≫ ((P).mapDerivedCategorySingleFunctor 0).hom.app F := by
  let K := (CochainComplex.singleFunctor (Sh X) 0).obj F
  let v := Q.map ((singleMapHomologicalComplex (P) (.up ℤ) 0).hom.app F)
  have hx : (P).mapDerivedCategoryFactors.hom.app K ≫ v =
      ((P).mapDerivedCategorySingleFunctor 0).hom.app F := by
    have eq := (P).mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app F
    apply (cancel_epi ((P).mapDerivedCategoryFactors.inv.app K)).mp
    rw [Iso.inv_hom_id_app_assoc]
    exact eq.symm
  change (((S Y (q:ℤ)).map b ≫ ((P).mapDerivedCategorySingleFunctor q).inv.app (C X)) ≫
    (P).mapDerivedCategory.map h ≫ (P).mapDerivedCategoryFactors.hom.app K) ≫ v = _
  simp only [Category.assoc, hx]

/-- Restricting in the source-shift convention induces inverse image on Ext. -/
theorem specialToExt_pullback (F : Sh X) (q : ℕ)
    (h : (S X (q:ℤ)).obj (C X) ⟶ (S X 0).obj F) :
    specialToExt Y q ((P).obj F) (hypercohomologyRestriction i q _ h ≫
        Q.map ((singleMapHomologicalComplex (P) (.up ℤ) 0).hom.app F)) =
      (Ext.mk₀ b).comp ((specialToExt X q F h).mapExactFunctor (P)) (zero_add q) := by
  apply Ext.ext
  rw [specialToExt_hom, hyperRestriction_single, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
    Ext.mapExactFunctor_hom, specialToExt_hom]
  have natural := (e Y q).inv.naturality b
  dsimp only [Functor.comp_map] at natural
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% natural, exactFunctor_singleShift_assoc]
  simp only [Functor.commShiftIso_hom_naturality_assoc]

/-- The specialization convention for restricting a total-space class agrees
with the derived pullback of its ordinary cohomology class. -/
theorem hypercohomologyRestriction_sections (F : Sh X) (q : ℕ)
    (h : (S X (q:ℤ)).obj (C X) ⟶ (S X 0).obj F) :
    specialFibreHypercohomology Y q ((P).obj F) (hypercohomologyRestriction i q _ h ≫
        Q.map ((singleMapHomologicalComplex (P) (.up ℤ) 0).hom.app F)) =
      derivedSectionsPullback i F q (specialFibreHypercohomology X q F h) := by
  change constantModuleExt_sections Y _ q (specialToExt Y q _ _) = _
  rw [specialToExt_pullback]
  exact constantModuleExt_sections_pullback i F q _


/-- The map from total-space hypercohomology to an ordinary generic-fibre
class is the ordinary cohomological restriction. -/
theorem totalToGenericSections_eq_derivedPullback (F : Sh X) (q : ℕ)
    (h : (S X (q:ℤ)).obj (C X) ⟶ (S X 0).obj F) :
    totalToGenericSections i F q h = derivedSectionsPullback i F q (specialFibreHypercohomology X q F h) :=
  (totalToGenericSections_eq_restriction i F q h).trans (hypercohomologyRestriction_sections i F q h)

/-- An ordinary generic-fibre restriction and the closed-fibre restriction of
the same total-space class agree at the nearby-cycle target. -/
theorem genericSectionsToNearby_derivedPullback {Z : Scheme.{0}} (j : Z ⟶ X) (F : Sh X) (q : ℕ)
    (h : (S X (q:ℤ)).obj (C X) ⟶ (S X 0).obj F) :
    genericSectionsToNearby i j F q (derivedSectionsPullback i F q (specialFibreHypercohomology X q F h)) =
      globalSpecialization i j F q (hypercohomologyRestriction j q _ h ≫
        Q.map ((singleMapHomologicalComplex (arithmeticPullback j M) (.up ℤ) 0).hom.app F)) := by
  rw [← totalToGenericSections_eq_derivedPullback]
  exact totalToGenericSections_specialization i j F q h

end DimensionGrowth.EtaleNearbyCycles
