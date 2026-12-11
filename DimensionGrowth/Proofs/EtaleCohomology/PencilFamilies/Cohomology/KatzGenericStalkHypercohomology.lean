/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericFibreHypercohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCoefficientSpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzClosedStalkHypercohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyMilnorCohomology
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! The generic end of Katz's completed pencil. The geometric point
of the original parameter line is the composite of the geometric
generic point of the completed trait with the trait map. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleNearbyCycles EtaleBaseChange EtaleSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing R]
  {Y : Scheme.{0}} (π : Y ⟶ Spec (.of (_root_.Polynomial k))) (t : Ω)
local notation "M" => ModuleCat.{0} R
local notation "η" => traitGenericParameter (Ω := Ω)
local notation "Tmap" => trait (k := k) t
local notation "sη" => (η).hom ≫ (Tmap)
local notation "Wη" => pullback π (sη)
local notation "family" => pullback π (Tmap)
local notation "familyBase" => pullback.snd π (Tmap)
local notation "familyProjection" => pullback.fst π (Tmap)
local notation "Uη" => pullback (η).hom (familyBase)
local notation "jη" => pullback.snd (η).hom (familyBase)
local notation "i₀" => traitSpecialMember π t
local notation "Z" => pullback π (pencilFieldParameter (k := k) t)

/-- The geometric generic member on the trait is the fibre of the
original pencil at the composite geometric parameter. -/
def traitGenericMemberIso : (Uη) ≅ (Wη) :=
  pullbackSymmetry _ _ ≪≫ pullbackLeftPullbackSndIso π (Tmap) (η).hom

omit [IsAlgClosed Ω] in
@[reassoc (attr := simp)]
theorem traitGenericMemberIso_projection :
    (traitGenericMemberIso π t).hom ≫ pullback.fst π (sη) = (jη) ≫ (familyProjection) := by
  simp [traitGenericMemberIso]

/-- Identify the restrictions of the original coefficient to the two models
of the geometric generic fibre. -/
def genericCoefficientIso :
    arithmeticPullback (pullback.fst π (sη)) M ⋙ arithmeticPullback (traitGenericMemberIso π t).hom M ≅
      arithmeticPullback (familyProjection) M ⋙ arithmeticPullback (jη) M :=
  (arithmeticPullbackComp M (traitGenericMemberIso π t).hom (pullback.fst π (sη))).symm ≪≫
    eqToIso (congrArg (fun a ↦ arithmeticPullback a M) (traitGenericMemberIso_projection π t)) ≪≫
    arithmeticPullbackComp M (jη) (familyProjection)

local notation "secη" => (sheafSections (Uη).smallEtaleTopology M).obj (op (baseObject (Uη)))

/-- The generic comparison respects every coefficient map, including
every reduction in the integral tower. -/
def genericStalkToTraitSectionsNat (q : ℕ) :
    (push π R).rightDerived q ⋙ (Scheme.pointSmallEtale (sη)).sheafFiber ⟶
      (arithmeticPullback (familyProjection) M ⋙ arithmeticPullback (jη) M) ⋙ (secη).rightDerived q :=
  stalkToFibreNat π (sη) q ≫
    Functor.whiskerLeft (arithmeticPullback (pullback.fst π (sη)) M)
      (globalSectionsIsoPullbackNat (R := R) (traitGenericMemberIso π t) q).hom ≫
    Functor.whiskerRight (genericCoefficientIso (R := R) π t).hom ((secη).rightDerived q)

/-- The higher direct-image stalk of the original pencil maps to ordinary
cohomology on the actual generic member used in the nearby-cycle complex. -/
def genericStalkToTraitSections (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    ((Scheme.pointSmallEtale (sη)).sheafFiber (A := M)).obj (((push π R).rightDerived q).obj F) ⟶
      ((secη).rightDerived q).obj ((arithmeticPullback (jη) M).obj ((arithmeticPullback (familyProjection) M).obj F)) :=
  (genericStalkToTraitSectionsNat π t q).app F

omit [IsAlgClosed Ω] in
/-- The comparison to generic sections is an isomorphism precisely at a
proper-base-change isomorphism on the original generic stalk. -/
theorem genericStalkToTraitSections_isIso_iff (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    IsIso (genericStalkToTraitSections π t F q) ↔ IsIso (stalkToFibre π F (sη) q) := by
  unfold genericStalkToTraitSections genericStalkToTraitSectionsNat
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  exact isIso_comp_right_iff _ _

/-- The generic stalk of the original pencil maps to the target of the
specialization on its completed trait. -/
def genericStalkToSpecializationTarget (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    ((Scheme.pointSmallEtale (sη)).sheafFiber (A := M)).obj (((push π R).rightDerived q).obj F) →+
      ((singleFunctor (Sheaf (Z).smallEtaleTopology M) (q : ℤ)).obj
        ((constantSheaf (Z).smallEtaleTopology M).obj (ModuleCat.of R R)) ⟶
          Q.obj (nearby (jη) (i₀) ((arithmeticPullback (familyProjection) M).obj F))) :=
  (genericSectionsToNearby (jη) (i₀) ((arithmeticPullback (familyProjection) M).obj F) q).comp
    (genericStalkToTraitSections π t F q).hom.toAddMonoidHom

omit [IsAlgClosed Ω] in
/-- Once the original generic stalk satisfies proper base change, its
comparison to nearby cycles is bijective exactly when restriction of
the direct-image complex to the closed member is bijective. -/
theorem genericStalkToSpecializationTarget_bijective_iff
    (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) (bc : IsIso (stalkToFibre π F (sη) q)) :
    Function.Bijective (genericStalkToSpecializationTarget π t F q) ↔
      Function.Bijective (hypercohomologyRestriction (i₀) (q : ℤ)
        (directImageComplex (jη) ((arithmeticPullback (jη) M).obj
          ((arithmeticPullback (familyProjection) M).obj F)))) := by
  let b := genericStalkToTraitSections π t F q
  have hb : Function.Bijective b := (ConcreteCategory.isIso_iff_bijective _).mp
    ((genericStalkToTraitSections_isIso_iff π t F q).mpr bc)
  exact (Function.Bijective.of_comp_iff _ hb).trans
    (genericSectionsToNearby_bijective_iff (jη) (i₀) _ q)

local notation "constantOn" X:arg => constantSheaf (Scheme.smallEtaleTopology X) M

/-- In every degree, the specialization range for a constant coefficient
on the completed pencil is the range for the pullback of that
coefficient from the original pencil. This includes each module of
the original integral tower. -/
theorem traitSpecializationRange_originalConstant (N : ModuleCat.{0} R) (m : ℤ) :
    let s := globalSpecialization (jη) (i₀)
      ((arithmeticPullback (familyProjection) M).obj ((constantOn Y).obj N)) m
    let s' := globalSpecialization (jη) (i₀) ((constantOn (family)).obj N) m
    (Function.Surjective s ↔ Function.Surjective s') ∧
      (Function.Bijective s ↔ Function.Bijective s') :=
  globalSpecialization_range_congr (jη) (i₀) (arithmeticPullbackConstant M (familyProjection) N) m

end DimensionGrowth.Katz.ProjectivePencil
