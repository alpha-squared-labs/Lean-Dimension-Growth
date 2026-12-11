/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericUnitsHigherRestriction

/-! Vanishing of cohomology of units and roots of unity on curves from
the corresponding unit cohomology on one-variable fields. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C]
  (p : C ⟶ Spec (.of k)) [LocallyOfFiniteType p] (dim : topologicalKrullDim C = 1)
local notation "K" => C.functionField
local notation "Gm" => etaleUnits (Spec K)

include p dim in
/-- In dimension one Hilbert 90 and Tsen supply the first two field tests.
Only the degrees from three through the requested degree enter here. -/
theorem geometricCurve_units_vanish_of_fields [CompactSpace C] (n : ℕ)
    (fields : ∀ i, 3 ≤ i → i ≤ n+2 → rationalFunctionFieldUnitsVanish k i) :
    Subsingleton (Sheaf.H.{0} (etaleUnits C) (n+2)) := by
  cases n with
  | zero => exact geometricCurve_units_H2 p dim
  | succ n =>
    let η := genericInclusion C
    have van (i : ℕ) (pos : 0 < i) (hi : i ≤ n+3)
        (E : Type) [Field E] (v : Spec (.of E) ⟶ Spec K) [Etale v] :
        Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of E))) i) := by
      rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h
      · exact EtaleField.etaleUnits_H1_subsingleton E
      · exact geometricGenericUnits_etaleField_H2 p dim E v
      · exact geometricGenericUnits_etaleField_of_rational p dim i (fields i h hi) E v
    have : Subsingleton (Sheaf.H.{0} Gm (n+3)) := van (n+3) (by omega) le_rfl K (𝟙 _)
    have inj := fieldPointHigherEdge_injective K η Gm (n+3) (fun q h ↦
      etaleFieldTest_units K (q+1) (van (q+1) (by omega) h.le))
    have : Subsingleton (genericUnitsCohomology C (n+3)) := inj.subsingleton
    exact (geometricCurve_higherUnitsEquiv p dim (n+1)).injective.subsingleton

include p dim in
/-- For every invertible modulus, higher roots-of-unity cohomology vanishes
once the corresponding bounded range of field-unit vanishings is known. -/
theorem geometricCurve_roots_vanish_of_fields [CompactSpace C] (m : ℕ) (pos : 0<m)
    (unit : IsUnit (m : Γ(C,⊤))) (n : ℕ)
    (fields : ∀ i, 3 ≤ i → i ≤ n+3 → rationalFunctionFieldUnitsVanish k i) :
    Subsingleton (Sheaf.H.{0} (etaleRoots C m) (n+3)) := by
  have := geometricCurve_units_vanish_of_fields p dim n (fun i hi le ↦ fields i hi (by omega))
  have := geometricCurve_units_vanish_of_fields p dim (n+1) fields
  apply (smallKummer_succ_subsingleton_iff C m pos unit (n+2)).2
  exact ⟨fun _ ↦ ⟨0,Subsingleton.elim _ _⟩,fun _ _ _ ↦ Subsingleton.elim _ _⟩

end DimensionGrowth.EtaleCompactSections
