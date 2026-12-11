/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceSectionsPullback
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzGenericStalkHypercohomology
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzGenericStalkHypercohomology

/-! Katz, Theorem 13. The actual specialization of the pencil stalks, followed
by the comparison at the geometric generic point, factors through cohomology
of the family over the completed trait. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleBaseChange EtaleSpecialization EtaleNearbyCycles
attribute [local instance] traitHenselian traitResidueClosed
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing R]
  {Y : Scheme.{0}} (π : Y ⟶ Spec (CommRingCat.of (_root_.Polynomial k))) (t : Ω)
local notation "M" => ModuleCat.{0} R
local notation "η" => (traitGenericParameter (Ω := Ω)).hom
local notation "jT" => trait (k := k) t
local notation "rη" => (η) ≫ (jT)
local notation "Wη" => pullback π (rη)
local notation "pT" => pullback.snd π (jT)
local notation "vT" => pullback.fst π (jT)
local notation "Uη" => pullback (η) (pT)
local notation "jη" => pullback.snd (η) (pT)
local notation "secs" V:arg => (sheafSections (Scheme.smallEtaleTopology V) M).obj (op (baseObject V))
local notation "coef" F:arg => (arithmeticPullback (vT) M).obj F

/-- Transport of ordinary cohomology from the original geometric fibre to the
isomorphic generic member of the completed family, with the original coefficient. -/
def originalGenericCohomologyIso (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    ((secs (Wη)).rightDerived q).obj ((arithmeticPullback (pullback.fst π (rη)) M).obj F) ≅
      ((secs (Uη)).rightDerived q).obj ((arithmeticPullback (jη) M).obj (coef F)) :=
  (globalSectionsIsoPullbackNat (R := R) (traitGenericMemberIso π t) q).app _ ≪≫
    ((secs (Uη)).rightDerived q).mapIso ((genericCoefficientIso π t).app F)

/-- In the completed pencil, transporting cohomology to its generic member
pulls back along the geometric-fibre isomorphism and then identifies coefficients. -/
theorem originalGenericCohomologyIso_eq_derivedPullback (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    (originalGenericCohomologyIso π t F q).hom =
      derivedSectionsPullback (traitGenericMemberIso π t).hom
        ((arithmeticPullback (pullback.fst π (rη)) M).obj F) q ≫
        ((secs (Uη)).rightDerived q).map ((genericCoefficientIso π t).hom.app F) :=
  congrArg (· ≫ ((secs (Uη)).rightDerived q).map ((genericCoefficientIso π t).hom.app F))
    (EtaleSlice.globalSectionsIso_eq_derivedPullback (traitGenericMemberIso π t) _ q)

omit [IsAlgClosed Ω] in
/-- The generic comparison in the pencil uses this precise transport. -/
theorem genericStalkToTraitSections_eq (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    genericStalkToTraitSections π t F q = stalkToFibre π F (rη) q ≫ (originalGenericCohomologyIso π t F q).hom := by
  simp only [genericStalkToTraitSections, genericStalkToTraitSectionsNat, originalGenericCohomologyIso,
    stalkToFibre, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.trans_hom, Functor.mapIso_hom]
  rfl

/-- Original stalk specialization followed by the comparison at the geometric
generic point, computed through ordinary cohomology of the completed family. -/
theorem specializationAt_genericSections (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    (specializationAt (k := k) t).sheafFiber.app (((push π R).rightDerived q).obj F) ≫
        genericStalkToTraitSections π t F q =
      closedHigherStalkToTraitCohomology (jT) π F q ≫
        traitCohomologyToOriginalFibre π (jT) (η) F q ≫ (originalGenericCohomologyIso π t F q).hom := by
  change stalkMap (jT) (η) _ ≫ _ = _
  rw [genericStalkToTraitSections_eq, ← Category.assoc, specialization_stalkToFibre, Category.assoc]

/-- The same equality at the target of the actual nearby-cycle specialization.
It holds separately for each original coefficient and each degree. -/
theorem specializationAt_nearbyTarget (F : Sheaf Y.smallEtaleTopology M) (q : ℕ)
    (x : ((closedEtalePoint (k := k) t).sheafFiber (A := M)).obj (((push π R).rightDerived q).obj F)) :
    genericStalkToSpecializationTarget π t F q
        ((specializationAt (k := k) t).sheafFiber.app (((push π R).rightDerived q).obj F) x) =
      genericSectionsToNearby (jη) (traitSpecialMember π t) (coef F) q
        ((originalGenericCohomologyIso π t F q).hom
          (traitCohomologyToOriginalFibre π (jT) (η) F q (closedHigherStalkToTraitCohomology (jT) π F q x))) := by
  change genericSectionsToNearby (jη) (traitSpecialMember π t) (coef F) q _ = _
  apply congrArg (genericSectionsToNearby (jη) (traitSpecialMember π t) (coef F) q)
  exact ConcreteCategory.congr_hom (specializationAt_genericSections π t F q) x

/-- At the actual nearby-cycle target of the pencil, the map through the
cohomology of the completed family pulls classes back to its original
geometric fibre and then transports the coefficient. -/
theorem specializationAt_nearbyTarget_pullback (F : Sheaf Y.smallEtaleTopology M) (q : ℕ)
    (x : ((closedEtalePoint (k := k) t).sheafFiber (A := M)).obj (((push π R).rightDerived q).obj F)) :
    genericStalkToSpecializationTarget π t F q
        ((specializationAt (k := k) t).sheafFiber.app (((push π R).rightDerived q).obj F) x) =
      genericSectionsToNearby (jη) (traitSpecialMember π t) (coef F) q
        ((originalGenericCohomologyIso π t F q).hom
          (((secs (Wη)).rightDerived q).map ((fibreCoefficientComp π (jT) (η)).hom.app F)
            (derivedSectionsPullback (fibreToBaseChanged π (jT) (η)) (coef F) q
              (closedHigherStalkToTraitCohomology (jT) π F q x)))) := by
  refine (specializationAt_nearbyTarget π t F q x).trans ?_
  apply congrArg (genericSectionsToNearby (jη) (traitSpecialMember π t) (coef F) q)
  apply congrArg ((originalGenericCohomologyIso π t F q).hom)
  let z := closedHigherStalkToTraitCohomology (jT) π F q x
  exact (ConcreteCategory.congr_hom (traitCohomologyToOriginalFibre_eq_pullback π (jT) (η) F q) z).trans
    (ModuleCat.comp_apply _ _ z)

end DimensionGrowth.Katz.ProjectivePencil
