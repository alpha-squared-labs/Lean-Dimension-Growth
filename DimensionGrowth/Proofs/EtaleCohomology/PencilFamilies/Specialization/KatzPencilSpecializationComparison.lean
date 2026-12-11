/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilTraitRestriction
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilClosedPointEvaluation
import all TauCeti.CategoryTheory.Sites.Point.Category
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilClosedPointEvaluation
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzClosedStalkHypercohomology
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange

/-! The comparison square between Katz pencil-stalk specialization and SGA 7
nearby cycles, and transfer of its range under the fibre comparison hypotheses. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory HomologicalComplex
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.HenselianPoint EtaleSpecialization EtaleBaseChange EtaleNearbyCycles
attribute [local instance] HasDerivedCategory.standard traitHenselian traitResidueClosed
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing R]
  {Y : Scheme.{0}} (π : Y ⟶ Spec (CommRingCat.of (_root_.Polynomial k))) (t : Ω)
local notation "M" => ModuleCat.{0} R
local notation "Tmap" => trait (k := k) t
local notation "r" => pencilFieldParameter (k := k) t
local notation "baseRing" => CommRingCat.of (PowerSeries Ω)
local notation "b" => traitSpecialMember π t
local notation "closed" => closedEtalePoint (k := k) t
local notation "v" => pullback.fst π (Tmap)
local notation "j" => pullback.snd (traitGenericParameter (Ω := Ω)).hom (pullback.snd π (Tmap))
local notation "pb" g:arg => arithmeticPullback g M
local notation "Γ" T:arg => (sheafSections (Scheme.smallEtaleTopology T) M).obj (op (baseObject T))
local notation "total" => pullback π (Tmap)
local notation "Z" => pullback π (r)

private theorem evaluationPoint_lift (U : (Spec (CommRingCat.of (_root_.Polynomial k))).Etale)
    (x : (closed).fiber.obj U) :
    (((closedEtalePointEvaluationIso (k := k) t).inv.hom.app U) x).left =
      traitClosedParameter (Ω := Ω) ≫ lift (Tmap) U x := by
  let z := Spec.map (CommRingCat.ofHom (PowerSeries.residueFieldOfPowerSeries (k := Ω)).toRingHom)
  rw [show traitClosedParameter (Ω := Ω) = z ≫ localClosedPoint (baseRing) by rfl, Category.assoc, (lift_spec (Tmap) U x).2]
  dsimp only [closedEtalePointEvaluationIso]
  rw [GrothendieckTopology.Point.isoMk_inv_hom]
  rfl

private theorem closedSections_comparison (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    (closedStalkToSectionsNat (R := R) π t q).app F = stalkToFibre π F (r) q ≫
      ((Γ (Z)).rightDerived q).map ((closedCoefficientIso (R := R) π t).hom.app F) := rfl

private theorem closedComparison_sections (F : Sheaf Y.smallEtaleTopology M) (q : ℕ)
    (x : ((closed).sheafFiber (A := M)).obj (((push π R).rightDerived q).obj F)) :
    specialFibreHypercohomology (Z) q ((pb (b)).obj ((pb (v)).obj F)) (specializationAtClosedComparison π t q F x) =
      (closedStalkToSectionsNat (R := R) π t q).app F
        ((GrothendieckTopology.Point.sheafFiberIso (closedEtalePointEvaluationIso (k := k) t) M).hom.app
          (((push π R).rightDerived q).obj F) x) :=
  (specialFibreHypercohomology (Z) q ((pb (b)).obj ((pb (v)).obj F))).apply_symm_apply _

omit [IsAlgClosed Ω] in
private theorem closedProjection_fst : (b) ≫ (v) = pullback.fst π (r) := pullback.lift_fst ..
omit [IsAlgClosed Ω] in
private theorem closedProjection_snd : (b) ≫ pullback.snd π (Tmap) = pullback.snd π (r) ≫ traitClosedParameter :=
  pullback.lift_snd ..

private theorem closedCoefficient_named :
    closedCoefficientIso (R := R) π t = eqToIso (congrArg (fun z ↦ pb z) (closedProjection_fst π t).symm) ≪≫
      arithmeticPullbackComp M (b) (v) := rfl

private theorem closedComparison_hom (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    ((closedEtalePointEvaluationIso (k := k) t).inv.sheafFiber.app (((push π R).rightDerived q).obj F) ≫
      stalkToFibre π F (r) q) ≫ ((Γ (Z)).rightDerived q).map ((closedCoefficientIso (R := R) π t).hom.app F) =
        closedHigherStalkToTraitCohomology (Tmap) π F q ≫ derivedSectionsPullback (b) ((pb (v)).obj F) q := by
  rw [closedCoefficient_named]
  exact specializedStalkToFibre_restriction (Ω := Ω) (A := baseRing) (R := R)
    π (Tmap) (traitClosedParameter (Ω := Ω)) (r) (traitClosedParameter_comp (k := k) t)
    (b) (closedProjection_fst π t) (closedProjection_snd π t)
    (closedEtalePointEvaluationIso (k := k) t).inv (evaluationPoint_lift (k := k) t) F q

/-- The evaluation-point comparison at the closed stalk is restriction of
the completed-family cohomology class to its chosen closed fibre. -/
theorem specializationAt_closedRestriction (F : Sheaf Y.smallEtaleTopology M) (q : ℕ)
    (x : ((closed).sheafFiber (A := M)).obj (((push π R).rightDerived q).obj F)) :
    specialFibreHypercohomology (Z) q ((pb (b)).obj ((pb (v)).obj F))
        (specializationAtClosedComparison π t q F x) =
      derivedSectionsPullback (b) ((pb (v)).obj F) q (closedHigherStalkToTraitCohomology (Tmap) π F q x) := by
  rw [closedComparison_sections, closedSections_comparison, GrothendieckTopology.Point.sheafFiberIso_hom]
  exact ConcreteCategory.congr_hom (closedComparison_hom π t F q) x

/-- The original specialization on the pencil's higher direct image commutes
with nearby-cycle specialization between the cohomology groups of its two
geometric fibres, with the actual point and coefficient comparisons. -/
theorem specializationAt_commutes (F : Sheaf Y.smallEtaleTopology M) (q : ℕ)
    (x : ((closed).sheafFiber (A := M)).obj (((push π R).rightDerived q).obj F)) :
    genericStalkToSpecializationTarget π t F q
        ((specializationAt (k := k) t).sheafFiber.app (((push π R).rightDerived q).obj F) x) =
      globalSpecialization (j) (b) ((pb (v)).obj F) q (specializationAtClosedComparison π t q F x) := by
  let G := (pb (v)).obj F
  let z := (specialFibreHypercohomology (total) q G).symm (closedHigherStalkToTraitCohomology (Tmap) π F q x)
  refine (specializationAt_totalClass π t F q x).trans ?_
  apply congrArg (globalSpecialization (j) (b) G q)
  apply (specialFibreHypercohomology (Z) q ((pb (b)).obj G)).injective
  rw [hypercohomologyRestriction_sections, specializationAt_closedRestriction]
  exact congrArg (derivedSectionsPullback (b) G q) ((specialFibreHypercohomology (total) q G).apply_symm_apply _)

/-- With the two fibre base-change isomorphisms and the nearby restriction
isomorphism in degree q, surjectivity and bijectivity transfer to the
original higher-direct-image stalk specialization in exactly that degree. -/
theorem specializationAt_range_iff (F : Sheaf Y.smallEtaleTopology M) (q : ℕ)
    (bc₀ : IsIso (stalkToFibre π F (r) q))
    (bcη : IsIso (stalkToFibre π F ((traitGenericParameter (Ω := Ω)).hom ≫ (Tmap)) q))
    (properRestriction : Function.Bijective (hypercohomologyRestriction (b) (q : ℤ)
      (directImageComplex (j) ((pb (j)).obj ((pb (v)).obj F))))) :
    let s := (specializationAt (k := k) t).sheafFiber.app (((push π R).rightDerived q).obj F)
    let g := globalSpecialization (j) (b) ((pb (v)).obj F) q
    (Function.Surjective s ↔ Function.Surjective g) ∧ (Function.Bijective s ↔ Function.Bijective g) := by
  intro s g
  let B := genericStalkToSpecializationTarget π t F q
  let A₀ := specializationAtClosedComparison π t q F
  have hB := (genericStalkToSpecializationTarget_bijective_iff π t F q bcη).mpr properRestriction
  have hA := specializationAtClosedComparison_bijective π t q F bc₀
  have square : B ∘ s = g ∘ A₀ := funext (specializationAt_commutes π t F q)
  constructor
  · rw [← Function.Surjective.of_comp_iff' hB s, ← Function.Surjective.of_comp_iff g hA.surjective]
    rw [square]
  · rw [← Function.Bijective.of_comp_iff' hB s, ← Function.Bijective.of_comp_iff g hA]
    rw [square]

end DimensionGrowth.Katz.ProjectivePencil
