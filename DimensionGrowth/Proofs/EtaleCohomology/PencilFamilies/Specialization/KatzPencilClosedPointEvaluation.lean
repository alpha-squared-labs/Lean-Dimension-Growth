/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzClosedStalkHypercohomology
public import TauCeti.CategoryTheory.Sites.Point.Category

/-! Katz, Theorem 13. The closed point used by the original stalk
specialization has the residue field of Ω[[s]]. Its identification with Ω
gives the source comparison on precisely that stalk. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.HenselianPoint EtaleSpecialization EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard traitHenselian traitResidueClosed
variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing R]
local notation "A" => CommRingCat.of (PowerSeries Ω)
local notation "P" => Spec (.of (_root_.Polynomial k))
local notation "closed" t:arg => closedEtalePoint (k := k) t
local notation "eval" t:arg => pencilFieldParameter (k := k) t

/-- The residue-field isomorphism identifies the closed étale point
of the chosen specialization with evaluation on the parameter line. -/
def closedEtalePointEvaluationIso (t : Ω) :
    (closed t) ≅ Scheme.pointSmallEtale (eval t) := by
  let r := Scheme.Spec.mapIso (PowerSeries.residueFieldOfPowerSeries (k := Ω)).toCommRingCatIso.op
  let e : Over.mk (eval t) ≅ Over.mk (localClosedPoint A ≫ trait (k := k) t) :=
    Over.isoMk r (by
      change r.hom ≫ localClosedPoint A ≫ trait (k := k) t = _
      rw [← Category.assoc]
      exact traitClosedParameter_comp t)
  exact GrothendieckTopology.Point.isoMk
    (Functor.isoWhiskerLeft (Scheme.Etale.forget P) (coyoneda.mapIso e.symm.op))

variable {Y : Scheme.{0}} (π : Y ⟶ Spec (.of (_root_.Polynomial k))) (t : Ω)

/-- The comparison on the closed source of `specializationAt` with the
source of the actual nearby-cycle cohomology map. -/
def specializationAtClosedComparison (q : ℕ) (G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)) :=
  (closedStalkToSpecializationSource π t q G).comp
    ((GrothendieckTopology.Point.sheafFiberIso (closedEtalePointEvaluationIso (k := k) t) (ModuleCat.{0} R)).hom.app
      (((push π R).rightDerived q).obj G)).hom.toAddMonoidHom

theorem specializationAtClosedComparison_bijective (q : ℕ) (G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R))
    (bc : IsIso (stalkToFibre π G (pencilFieldParameter (k := k) t) q)) :
    Function.Bijective (specializationAtClosedComparison π t q G) := by
  let e := (GrothendieckTopology.Point.sheafFiberIso (closedEtalePointEvaluationIso (k := k) t)
    (ModuleCat.{0} R)).app (((push π R).rightDerived q).obj G)
  exact (closedStalkToSpecializationSource_bijective π t q G bc).comp e.toLinearEquiv.bijective

end DimensionGrowth.Katz.ProjectivePencil
