/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyCharts
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeGenericDerived

/-! The open used for relative compact support is the inverse image of the
complement of the universal projective hyperplane. Its closed complement
is the actual polynomial section on the affine chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ} (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j})
variable (e : Fin (d+1) ≃ Option (Fin d)) (R : Type) [CommRing R]
local notation "T" => MvPolynomial (Fin (d+1)) R
local notation "u" => (X : Fin (d+1) → T)
local notation "cA" S:arg => indexedChart j.succ (sectionAmbientIndex j a e) S
local notation "f" => Spec.map (CommRingCat.ofHom (sectionAffineMap j a e (u)).toRingHom)
local notation "χ" => Spec.map (CommRingCat.ofHom (MvPolynomial.map (C : R →+* T) (σ := Fin (d+1))))
local notation "p" => projModelMap (d+1) (C : R →+* T)
local notation "H" => projectiveIncidence (u)
local notation "O" => incidenceComplement (H)

/-- The total affine chart is the spatial chart pulled back from the field
to the full affine coefficient space. -/
theorem affineSpatialParameterSquare : IsPullback (χ) (cA (T)) (cA R) (p) :=
  (indexedChart_baseChange_isPullback j.succ (sectionAmbientIndex j a e) (C : R →+* T)).flip

abbrev affineSectionComplement := (cA (T)) ⁻¹ᵁ (O)

theorem affineSectionComplement_ranges :
    Set.range (affineSectionComplement j a e R).ι.base = (Set.range (f).base)ᶜ :=
  incidenceComplement_range (cA (T)) (indexedChart j a (T)) (H) (f) (sectionAffineMap_isPullback j a e (u)).flip

theorem affineSectionComplement_isPullback :
    IsPullback (affineSectionComplement j a e R).ι ((cA (T)) ∣_ (O)) (cA (T)) (O).ι :=
  (isPullback_morphismRestrict (cA (T)) (O)).flip

end DimensionGrowth.BettiIncidenceBaseChange
