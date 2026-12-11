/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHypercohomologySectionsPullback
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilGenericSpecializationSquare
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSectionsPullbackComposition
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzGenericStalkHypercohomology
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeRectangle
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSectionsPullbackComposition
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkFibreThroughBase

/-! Stalk specialization at the geometric generic point of the pencil, computed
by restricting one class on the completed family to its two fibres. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleBaseChange EtaleSpecialization EtaleNearbyCycles Stacks.EtaleCohomology
attribute [local instance] traitHenselian traitResidueClosed adjointPush EtaleNearbyCycles.pullback_finiteLimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing R]
  {Y : Scheme.{0}} (π : Y ⟶ Spec (CommRingCat.of (_root_.Polynomial k))) (t : Ω)
local notation "M" => ModuleCat.{0} R
local notation "η" => (traitGenericParameter (Ω := Ω)).hom
local notation "Tmap" => trait (k := k) t
local notation "e" => (traitGenericMemberIso π t).hom
local notation "i" => fibreToBaseChanged π (Tmap) (η)
local notation "j" => pullback.snd (η) (pullback.snd π (Tmap))
local notation "v" => pullback.fst π (Tmap)
local notation "a" => pullback.fst π ((η) ≫ (Tmap))
local notation "pb" g:arg => arithmeticPullback g M
local notation "Γ" T:arg => (sheafSections (Scheme.smallEtaleTopology T) M).obj (op (baseObject T))

omit [IsAlgClosed Ω] in
/-- The fibre isomorphism commutes with the two maps to the completed family. -/
theorem traitGenericMemberIso_toFamily : (e) ≫ (i) = (j) := by
  apply pullback.hom_ext
  · rw [Category.assoc, fibreToBaseChanged_fst, traitGenericMemberIso_projection]
  · simp [traitGenericMemberIso, pullback.condition]

omit [IsAlgClosed Ω] in
/-- The two changes of coefficient along the original geometric generic fibre
give the canonical comparison for the generic inclusion in the completed pencil. -/
theorem genericCoefficient_comp (F : Sheaf Y.smallEtaleTopology M) :
    (pb (e)).map ((fibreCoefficientComp π (Tmap) (η)).hom.app F) ≫ (genericCoefficientIso π t).hom.app F =
      (smallEtaleSheafPullbackComp' M (e) (i) (j) (traitGenericMemberIso_toFamily π t).symm).hom.app ((pb (v)).obj F) := by
  let w := (traitGenericMemberIso_toFamily π t).symm
  let z := (fibreToBaseChanged_fst π (Tmap) (η)).symm
  let p := (traitGenericMemberIso_projection π t).symm
  let c₁ := smallEtaleSheafPullbackComp' M (i) (v) (a) z
  let c₂ := smallEtaleSheafPullbackComp' M (e) (a) ((j) ≫ (v)) p
  let c₃ := smallEtaleSheafPullbackComp' M (j) (v) ((j) ≫ (v)) rfl
  have h₁ : (fibreCoefficientComp π (Tmap) (η) (R := R)).hom = c₁.hom := by
    rw [namedPullbackComp_hom]; rfl
  have h₂ : (genericCoefficientIso π t (R := R)).hom = c₂.hom ≫ c₃.inv := by
    rw [namedPullbackComp_hom, pullbackComp_named]
    simp only [eqToHom_refl, Category.id_comp, genericCoefficientIso, Iso.trans_hom, Iso.symm_hom,
      eqToIso.hom, Category.assoc]
  rw [h₁, h₂, NatTrans.comp_app, ← Category.assoc]
  have pent := smallEtaleSheafPullbackCompApp_assoc M (e) (i) (v) (j) w (a) z ((j) ≫ (v)) rfl p F
  change _ ≫ c₃.hom.app F = (pb (e)).map (c₁.hom.app F) ≫ c₂.hom.app F at pent
  rw [← pent, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rfl

/-- The route through the original geometric fibre computes restriction
to the geometric generic fibre of the completed family. -/
theorem traitCohomology_genericRestriction (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    traitCohomologyToOriginalFibre π (Tmap) (η) F q ≫ (originalGenericCohomologyIso π t F q).hom =
      derivedSectionsPullback (j) ((pb (v)).obj F) q := by
  let I := fibreCoefficientComp (R := R) π (Tmap) (η)
  let E := genericCoefficientIso (R := R) π t
  let U := pullback (η) (pullback.snd π (Tmap))
  let W := pullback π ((η) ≫ (Tmap))
  let G := (pb (v)).obj F
  let C := smallEtaleSheafPullbackComp' M (e) (i) (j) (traitGenericMemberIso_toFamily π t).symm
  let D := (Γ U).rightDerived q
  let α := DerivedComparison.deriveSquare (V := 𝟭 M) (U := pb (e)) ((Γ W).rightUnitor.hom ≫ ordinarySectionsPullback (e)) q
  have nat := α.naturality (I.hom.app F)
  change ((Γ W).rightDerived q).map (I.hom.app F) ≫ derivedSectionsPullback (e) _ q =
    derivedSectionsPullback (e) _ q ≫ D.map ((pb (e)).map (I.hom.app F)) at nat
  rw [traitCohomologyToOriginalFibre_eq_pullback, originalGenericCohomologyIso_eq_derivedPullback]
  change (derivedSectionsPullback (i) G q ≫ ((Γ W).rightDerived q).map (I.hom.app F)) ≫
    derivedSectionsPullback (e) _ q ≫ D.map (E.hom.app F) = _
  rw [Category.assoc, ← Category.assoc (((Γ W).rightDerived q).map _), nat,
    Category.assoc (derivedSectionsPullback (e) _ q), ← D.map_comp, genericCoefficient_comp,
    ← Category.assoc]
  erw [derivedSectionsPullback_comp (e) (i) (j) (traitGenericMemberIso_toFamily π t).symm G q]
  change (derivedSectionsPullback (j) G q ≫ D.map (C.inv.app G)) ≫ D.map (C.hom.app G) = _
  rw [Category.assoc, ← D.map_comp, C.inv_hom_id_app]
  exact (congrArg (derivedSectionsPullback (j) G q ≫ ·) (D.map_id ((pb (j)).obj G))).trans (Category.comp_id _)

/-- At the geometric generic point of the original pencil, stalk
specialization is computed by pulling the total-space class back to the
generic member of the completed pencil. -/
theorem specializationAt_totalRestriction (F : Sheaf Y.smallEtaleTopology M) (q : ℕ)
    (x : ((closedEtalePoint (k := k) t).sheafFiber (A := M)).obj (((push π R).rightDerived q).obj F)) :
    genericStalkToSpecializationTarget π t F q
        ((specializationAt (k := k) t).sheafFiber.app (((push π R).rightDerived q).obj F) x) =
      genericSectionsToNearby (j) (traitSpecialMember π t) ((pb (v)).obj F) q
        (derivedSectionsPullback (j) ((pb (v)).obj F) q (closedHigherStalkToTraitCohomology (Tmap) π F q x)) := by
  refine (specializationAt_nearbyTarget π t F q x).trans ?_
  apply congrArg (genericSectionsToNearby (j) (traitSpecialMember π t) ((pb (v)).obj F) q)
  exact ConcreteCategory.congr_hom (traitCohomology_genericRestriction π t F q)
    (closedHigherStalkToTraitCohomology (Tmap) π F q x)

open DerivedCategory HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
local notation "total" => pullback π (Tmap)

/-- The original pencil-stalk specialization and nearby-cycle specialization
agree on the closed restriction of the class over the completed family. -/
theorem specializationAt_totalClass (F : Sheaf Y.smallEtaleTopology M) (q : ℕ)
    (x : ((closedEtalePoint (k := k) t).sheafFiber (A := M)).obj (((push π R).rightDerived q).obj F)) :
    let G := (pb (v)).obj F
    let z := (specialFibreHypercohomology (total) q G).symm (closedHigherStalkToTraitCohomology (Tmap) π F q x)
    genericStalkToSpecializationTarget π t F q
        ((specializationAt (k := k) t).sheafFiber.app (((push π R).rightDerived q).obj F) x) =
      globalSpecialization (j) (traitSpecialMember π t) G q
        (hypercohomologyRestriction (traitSpecialMember π t) q _ z ≫
          Q.map ((singleMapHomologicalComplex (pb (traitSpecialMember π t)) (.up ℤ) 0).hom.app G)) := by
  intro G z
  rw [specializationAt_totalRestriction]
  refine Eq.trans ?_ (genericSectionsToNearby_derivedPullback (j) (traitSpecialMember π t) G q z)
  rw [show specialFibreHypercohomology (total) q G z = _ from AddEquiv.apply_symm_apply ..]

end DimensionGrowth.Katz.ProjectivePencil
