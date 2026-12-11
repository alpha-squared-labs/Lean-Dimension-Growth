/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHypercohomologySectionsPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacks095TTransfer
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherStalkRectangle
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSectionsEvaluation

/-! Proper base change on a strictly local base, for the restriction map on
hypercohomology used in Katz's specialization. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory HomologicalComplex
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections EtaleCompactSections.HenselianPoint EtaleNearbyCycles
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard pullback_finiteLimits
variable {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω]
local notation "M" => ModuleCat.{0} R
local notation "Sh" T:arg => Sheaf (Scheme.smallEtaleTopology T) M
variable {A : CommRingCat.{0}} [HenselianLocalRing A]
variable (η : Spec (CommRingCat.of Ω) ⟶ Spec A)
  (e : Spec (CommRingCat.of Ω) ≅ Spec (CommRingCat.of (IsLocalRing.ResidueField A)))
  (he : η = e.hom ≫ localClosedPoint A)

include e he in
/-- Evaluation at the closed point is unchanged by the chosen residue-field identification. -/
theorem traitSectionsGerm_closed_isIso (G : Sh (Spec A)) : IsIso ((traitSectionsGerm η).app G) := by
  let P := Scheme.pointSmallEtale η
  let B := baseObject (Spec A)
  let x : P.fiber.obj B := Over.homMk η (Category.comp_id _)
  have init : IsInitial (P.fiber.elementsMk B x) := by
    apply Functor.Elements.isInitialOfExistsUnique
    intro U y
    have hy : y.left ≫ U.hom = η := Over.w y
    obtain ⟨h, ⟨over, closed⟩, uniq⟩ := existsUnique_lift_localClosedPoint A U.hom (e.inv ≫ y.left)
      (by rw [Category.assoc, hy, he, e.inv_hom_id_assoc])
    refine ⟨MorphismProperty.Over.homMk h over, Over.OverMorphism.ext ?_, fun v hv ↦ ?_⟩
    · change η ≫ h = y.left
      exact (congrArg (· ≫ h) he).trans (by rw [Category.assoc, closed, e.hom_inv_id_assoc])
    · apply MorphismProperty.Over.Hom.ext
      apply uniq v.left
      refine ⟨MorphismProperty.Over.w v, ?_⟩
      have hv' : η ≫ v.left = y.left := congrArg Over.Hom.left hv
      exact ((congrArg (fun z ↦ e.inv ≫ z ≫ v.left) he).trans
        (by rw [Category.assoc, e.inv_hom_id_assoc])).symm.trans (congrArg (e.inv ≫ ·) hv')
  change IsIso (P.toPresheafFiber B x G.obj)
  rw [← P.presheafFiberIsoOfIsInitial_hom_app M x init]
  infer_instance

variable [IsSepClosed (IsLocalRing.ResidueField A)]
variable {X W : Scheme.{0}} (f : X ⟶ Spec A) (a : W ⟶ X) (b : W ⟶ Spec (CommRingCat.of Ω))

include e he in
/-- The actual derived restriction to a geometric closed fibre is invertible for
bounded-exponent sheaves if the structural morphism satisfies Tag 095T. -/
theorem derivedSectionsPullback_closed_isIso_of_stacks095T (sq : IsPullback a b f η)
    (hf : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} f)
    (F : Sh X) (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0) (q : ℕ) :
    IsIso (derivedSectionsPullback a F q) := by
  have := traitSectionsGerm_closed_isIso η e he (((push f R).rightDerived q).obj F)
  have := higher_isIso_of_stacks095T_of_annihilator f η a b sq hf F N pos ann q
  rw [traitHigherRestriction_eq_pullback a f η b sq.w F q]
  unfold higherOnStalk
  infer_instance

variable {Z Y : Scheme.{0}} (i : Z ⟶ Y)
local notation "P" => arithmeticPullback i M

/-- On a degree-zero coefficient complex the bijectivity of hypercohomology restriction
follows from invertibility of the corresponding ordinary cohomology map. -/
theorem hypercohomologyRestriction_single_bijective (F : Sh Y) (q : ℕ)
    (h : IsIso (derivedSectionsPullback i F q)) :
    Function.Bijective (hypercohomologyRestriction i q ((CochainComplex.singleFunctor (Sh Y) 0).obj F)) := by
  let v := Q.mapIso ((singleMapHomologicalComplex (P) (.up ℤ) 0).app F)
  let C := (constantSheaf Z.smallEtaleTopology M).obj (ModuleCat.of R R)
  let target := (Iso.refl ((singleFunctor (Sh Z) (q : ℤ)).obj C)).homCongr v
  let t := specialFibreHypercohomology Z q ((P).obj F)
  let u := specialFibreHypercohomology Y q F
  apply (Function.Bijective.of_comp_iff' (t.bijective.comp target.bijective) _).1
  have eq : (t ∘ target) ∘ hypercohomologyRestriction i q _ = derivedSectionsPullback i F q ∘ u := by
    funext x
    simpa [target, v, t, u, Iso.homCongr, Function.comp_def] using hypercohomologyRestriction_sections i F q x
  rw [eq]
  exact (ConcreteCategory.bijective_of_isIso (derivedSectionsPullback i F q)).comp u.bijective

end DimensionGrowth.EtaleBaseChange
