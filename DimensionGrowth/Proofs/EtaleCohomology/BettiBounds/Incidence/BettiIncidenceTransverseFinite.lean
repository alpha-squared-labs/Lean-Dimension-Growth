/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceTensorBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceProductCoordinates
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceFiniteTypeTensor

/-! On a finite-type intercept chart the transverse open direct image has zero
restriction to the spatial boundary. The coordinate product makes the
finite-coefficient tensor base-change theorem (Stacks 0F1N) applicable. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open Stacks.EtaleCohomology.EtaleCoefficients
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k A : Type) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
variable (f : A) (n : ℕ) [NeZero n] (invertible : IsUnit (n : k))
local notation "J" => Polynomial.X - Polynomial.C f
local notation "Λ" => ULift.{1} (ZMod n)
local notation "π" => Spec.algebraMap A (Polynomial A)
local notation "h" => Spec.algebraMap (Polynomial A) (Localization.Away (J))
local notation "g" => Spec.algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k))

include k invertible in
/-- On the actual complement of the intercept graph, arbitrary spatial
coefficients give a direct image with zero restriction wherever the spatial
complex restricts to zero. -/
theorem interceptComplement_boundaryZero {D : Scheme.{0}} (i : D ⟶ Spec (.of (Polynomial A)))
    (E : DerivedModules Λ (Spec (.of A))) (boundary : IsZero ((pullback Λ (i ≫ π)).obj E)) :
    IsZero ((pullback Λ i).obj ((pushforward Λ (h)).obj ((pullback Λ (h)).obj ((pullback Λ (π)).obj E)))) := by
  obtain ⟨e, sq⟩ := transverseComplement_product k A f
  let t := Spec.map (CommRingCat.ofHom (transverseCoordinate k A f))
  have : LocallyOfFiniteType (Spec.algebraMap k A) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (Spec.algebraMap k (Polynomial k)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (g) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact transverseDirectImage_boundaryZero Λ t (g) (h) e sq.w i _
    (boundary.of_iso ((pullbackCompIso Λ i (π)).app E))
    (finiteTypeTensorBaseChange k n invertible (Spec.algebraMap k A)
      (Spec.algebraMap k (Polynomial k)) (π) t (h) e (g)
      (transverseCoordinate_product k A f) sq E _)

end DimensionGrowth.BettiIncidenceBaseChange
