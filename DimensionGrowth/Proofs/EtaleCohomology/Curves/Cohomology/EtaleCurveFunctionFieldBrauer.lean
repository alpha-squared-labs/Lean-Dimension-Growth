/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricFunctionField
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericBrauerRestriction

/-! If the function field of an integral scheme is finite over a geometric
rational function field, the Cartier connecting map identifies its full
cohomological Brauer group with H¹ of the sheaf of Cartier divisors. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.EtaleCompactSections
variable (k : Type) [Field k] [IsAlgClosed k] (C : Scheme.{0}) [IsIntegral C]
  [Algebra (RatFunc k) C.functionField] [FiniteDimensional (RatFunc k) C.functionField]

include k in
/-- The canonical connecting map is an isomorphism in every characteristic,
with no regularity or properness assumption on the integral scheme. -/
def curveCartierBrauerEquiv :
    Sheaf.H.{0} (etaleCartierSequence C).X₃ 1 ≃+ Sheaf.H.{0} (etaleUnits C) 2 := by
  let D := etaleCartierSequence C
  let η := genericInclusion C
  let G := etaleUnits (Spec C.functionField)
  have h₁ : Subsingleton (Sheaf.H.{0} D.X₂ 1) :=
    pushforward_H1_vanishes η G (EtaleField.etaleUnits_H1_subsingleton C.functionField)
  have : Subsingleton (Sheaf.H.{0} G 2) := EtaleField.etaleUnits_H2_subsingleton k C.functionField
  have h₂ : Subsingleton (Sheaf.H.{0} D.X₂ 2) := (fieldPointBrauerEdge_injective η).subsingleton
  exact AddEquiv.ofBijective _ (Sheaf.H.δ_bijective (etaleCartierSequence_shortExact C) 1 2 rfl h₁ h₂)

include k in
/-- Absence of two-torsion in Cartier divisor H¹ suffices for the
two-torsion Brauer input of the Kummer degree formula. -/
theorem curveBrauer_two_torsion_of_cartier
    (ht : ∀ a : Sheaf.H.{0} (etaleCartierSequence C).X₃ 1, 2 • a = 0 → a = 0)
    (b : Sheaf.H.{0} (etaleUnits C) 2) (hb : 2 • b = 0) : b = 0 := by
  let e := curveCartierBrauerEquiv k C
  apply e.symm.injective
  rw [map_zero]
  exact ht _ (by rw [← map_nsmul,hb,map_zero])

/-- On an integral geometric curve a rational parameter is supplied by its
dimension. The equivalence is the Cartier connecting map. -/
def geometricCartierBrauerEquiv {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (dim : topologicalKrullDim X = 1) :
    Sheaf.H.{0} (etaleCartierSequence X).X₃ 1 ≃+ Sheaf.H.{0} (etaleUnits X) 2 := by
  let par := EtaleField.geometricFunctionField_finite_parameter f dim
  let p := par.choose
  let := p.toAlgebra
  let : FiniteDimensional (RatFunc k) X.functionField := par.choose_spec.2
  exact curveCartierBrauerEquiv k X

end DimensionGrowth.EtaleCompactSections
