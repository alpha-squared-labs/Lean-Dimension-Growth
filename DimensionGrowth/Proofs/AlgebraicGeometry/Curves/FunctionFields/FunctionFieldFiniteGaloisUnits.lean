/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldAlgebraicTsen
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! The two finite-group inputs to Tate's triviality criterion, expressed
on the actual restriction of the Galois unit module to every subgroup.
For a cyclic group the periodic resolution immediately gives every
positive degree. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits groupCohomology Rep
namespace DimensionGrowth.FunctionFieldTsen

variable (k K L : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (RatFunc k) K]
  [Algebra.IsAlgebraic (RatFunc k) K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
local notation "A" => Rep.ofMulDistribMulAction Gal(L/K) Lˣ

omit [IsGalois K L] in
/-- Hilbert 90 on the actual group cohomology object. -/
theorem finite_units_H1 : IsZero (groupCohomology A 1) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro a
  induction a using H1_induction_on with
  | _ z =>
    apply (H1π_eq_zero_iff z).mpr
    exact (coboundariesOfIsMulCoboundary₁ (isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _
      (isMulCocycle₁_of_mem_cocycles₁ _ z.property))).property

include k in
/-- Tsen on the second ordinary group cohomology object. -/
theorem finite_units_H2 : IsZero (groupCohomology A 2) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro a
  induction a using H2_induction_on with
  | _ z =>
    apply (H2π_eq_zero_iff z).mpr
    exact (coboundariesOfIsMulCoboundary₂ (algebraicExtension_finiteGalois_coboundary k K L _
      (isMulCocycle₂_of_mem_cocycles₂ _ z.property))).property

include k in
/-- Hilbert 90 and Tsen on every subgroup, regarded as the group over
its fixed field. -/
theorem finite_units_subgroup_low (S : Subgroup Gal(L/K)) :
    IsZero (groupCohomology (res S.subtype A) 1) ∧ IsZero (groupCohomology (res S.subtype A) 2) := by
  obtain ⟨E,rfl⟩ : ∃ E : IntermediateField K L, E.fixingSubgroup=S :=
    ⟨_,IntermediateField.fixingSubgroup_fixedField S⟩
  let := ((algebraMap K E).comp (algebraMap (RatFunc k) K)).toAlgebra
  let : IsScalarTower (RatFunc k) K E := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic (RatFunc k) E := Algebra.IsAlgebraic.trans (RatFunc k) K E
  let eq (n : ℕ) : groupCohomology (res E.fixingSubgroup.subtype A) n ≅
      groupCohomology (Rep.ofMulDistribMulAction Gal(L/E) Lˣ) n :=
    groupCohomology.mapIso E.fixingSubgroupEquiv (LinearEquiv.refl ℤ _) (fun _ ↦ rfl) n
  exact ⟨(eq 1).isZero_iff.mpr (finite_units_H1 E L),(eq 2).isZero_iff.mpr (finite_units_H2 k E L)⟩

/-- Two consecutive low degrees detect all positive degrees on a cyclic
group by the actual alternating norm resolution. -/
theorem finiteCyclic_positive_vanishing {R G : Type} [CommRing R] [Group G] [Finite G] [IsCyclic G]
    (M : Rep R G) (one : IsZero (groupCohomology M 1)) (two : IsZero (groupCohomology M 2)) (n : ℕ) :
    IsZero (groupCohomology M (n+1)) := by
  let := Fintype.ofFinite G
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=G)
  rcases Nat.even_or_odd (n+1) with even | odd
  · let e := FiniteCyclicGroup.groupCohomologyIsoEven M g hg (n+1) even
    exact e.isZero_iff.mpr ((FiniteCyclicGroup.groupCohomologyIsoEven M g hg 2 even_two).isZero_iff.mp two)
  · let e := FiniteCyclicGroup.groupCohomologyIsoOdd M g hg (n+1) odd
    exact e.isZero_iff.mpr ((FiniteCyclicGroup.groupCohomologyIsoOdd M g hg 1 odd_one).isZero_iff.mp one)

include k in
/-- The whole positive ordinary cohomology on any cyclic subgroup. -/
theorem finite_units_subgroup_cyclic (S : Subgroup Gal(L/K)) [IsCyclic S] (n : ℕ) :
    IsZero (groupCohomology (res S.subtype A) (n+1)) := by
  obtain ⟨one,two⟩ := finite_units_subgroup_low k K L S
  exact finiteCyclic_positive_vanishing _ one two n

end DimensionGrowth.FunctionFieldTsen
