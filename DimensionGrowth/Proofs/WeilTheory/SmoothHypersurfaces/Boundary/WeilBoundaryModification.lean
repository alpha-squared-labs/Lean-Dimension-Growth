/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryBlowup
public import StacksFrontier.AlgebraicGeometry.Blowup.StrictTransform
public import StacksFrontier.AlgebraicGeometry.Blowup.Proper
public import StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleDominating

/-! A global ambient modification for the two pole orders. The centres
are the intersections of the two currently marked divisors. In the next
stage the markings are their indicated strict transform and the exceptional
divisor. This is the geometric counterpart of the Euclidean coordinate
substitutions in `principalizeBoundaryPowers`. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Blowup
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The ideal of a boundary component's strict transform as a closed
subscheme of the ambient blowup. -/
def strictBoundaryIdeal {X : Scheme.{0}} (D I : X.IdealSheafData) : (Stacks.Blowup.blowUp I).IdealSheafData :=
  (strictTransformι D.subschemeι I ≫ blowUpPullbackToBlowUp D.subschemeι I).ker

/-- Blow up the one remaining mixed chart at each step, choosing its
global centre as the scheme-theoretic intersection of the two marked
divisors. The returned morphism is over the *original* ambient scheme. -/
def euclideanBoundaryModification (X : Scheme.{0}) (D H : X.IdealSheafData) (d q : ℕ) : Over X :=
  if _stop : d = 0 ∨ q = 0 then Over.mk (𝟙 X)
  else
    let I := D ⊔ H
    let E := Stacks.Blowup.exceptionalIdeal I
    if _le : d ≤ q then
      (Over.map (Stacks.Blowup.blowUpToBase I)).obj
        (euclideanBoundaryModification (Stacks.Blowup.blowUp I) (strictBoundaryIdeal D I) E d (q-d))
    else
      (Over.map (Stacks.Blowup.blowUpToBase I)).obj
        (euclideanBoundaryModification (Stacks.Blowup.blowUp I) E (strictBoundaryIdeal H I) (d-q) q)
termination_by d+q
decreasing_by all_goals omega

/-- The whole specified sequence is a proper modification for any
locally Noetherian base; each centre is defined by a coherent ideal. -/
theorem euclideanBoundaryModification_proper (X : Scheme.{0}) [IsLocallyNoetherian X]
    (D H : X.IdealSheafData) (d q : ℕ) : IsProper (euclideanBoundaryModification X D H d q).hom := by
  by_cases stop : d = 0 ∨ q = 0
  · rw [euclideanBoundaryModification, dite_eq_left stop]
    exact inferInstanceAs (IsProper (𝟙 X))
  · let I := D ⊔ H
    let p := Stacks.Blowup.blowUpToBase I
    have proper : IsProper p := instIsProperBlowUpToBase I
    have : LocallyOfFiniteType p := proper.toLocallyOfFiniteType
    have : IsLocallyNoetherian (Stacks.Blowup.blowUp I) := LocallyOfFiniteType.isLocallyNoetherian p
    rw [euclideanBoundaryModification,dite_eq_right stop]
    by_cases le : d ≤ q
    · rw [dite_eq_left le]
      have := euclideanBoundaryModification_proper (Stacks.Blowup.blowUp I) (strictBoundaryIdeal D I) (Stacks.Blowup.exceptionalIdeal I) d (q-d)
      exact inferInstanceAs (IsProper (_ ≫ p))
    · rw [dite_eq_right le]
      have := euclideanBoundaryModification_proper (Stacks.Blowup.blowUp I) (Stacks.Blowup.exceptionalIdeal I) (strictBoundaryIdeal H I) (d-q) q
      exact inferInstanceAs (IsProper (_ ≫ p))
termination_by d+q
decreasing_by all_goals omega

/-- The modification preserves the original open away from the first
centre. At every later stage the new centre is contained in the exceptional
divisor of its predecessor. -/
theorem euclideanBoundaryModification_iso (X : Scheme.{0}) (D H : X.IdealSheafData) (d q : ℕ)
    (U : X.Opens) (disjoint : (U : Set X) ⊆ ((D ⊔ H).support : Set X)ᶜ) :
    IsIso ((euclideanBoundaryModification X D H d q).hom ∣_ U) := by
  by_cases stop : d = 0 ∨ q = 0
  · rw [euclideanBoundaryModification,dite_eq_left stop]
    exact inferInstanceAs (IsIso ((𝟙 X) ∣_ U))
  · let I := D ⊔ H
    let p := Stacks.Blowup.blowUpToBase I
    let E := Stacks.Blowup.exceptionalIdeal I
    have : IsIso (p ∣_ U) := isIso_blowUpToBase_restrict_of_subset_compl_support_reesData I U disjoint
    have outside : (p ⁻¹ᵁ U : Set (Stacks.Blowup.blowUp I)) ⊆ (E.support : Set _)ᶜ := by
      intro x hx bad
      have mem : p x ∈ I.support := by
        change x ∈ (I.comap p).support at bad
        rw [Scheme.IdealSheafData.support_comap] at bad
        exact bad
      exact disjoint hx mem
    rw [euclideanBoundaryModification,dite_eq_right stop]
    by_cases le : d ≤ q
    · rw [dite_eq_left le]
      let D' := strictBoundaryIdeal D I
      have h := euclideanBoundaryModification_iso (Stacks.Blowup.blowUp I) D' E d (q-d) (p ⁻¹ᵁ U)
        (fun x hx bad ↦ outside hx (by rw [Scheme.IdealSheafData.support_sup] at bad; exact bad.2))
      change IsIso (((euclideanBoundaryModification _ D' E _ _).hom ≫ p) ∣_ U)
      rw [morphismRestrict_comp]; infer_instance
    · rw [dite_eq_right le]
      let H' := strictBoundaryIdeal H I
      have h := euclideanBoundaryModification_iso (Stacks.Blowup.blowUp I) E H' (d-q) q (p ⁻¹ᵁ U)
        (fun x hx bad ↦ outside hx (by rw [Scheme.IdealSheafData.support_sup] at bad; exact bad.1))
      change IsIso (((euclideanBoundaryModification _ E H' _ _).hom ≫ p) ∣_ U)
      rw [morphismRestrict_comp]; infer_instance
termination_by d+q
decreasing_by all_goals omega

end DimensionGrowth.WeilDeformation
