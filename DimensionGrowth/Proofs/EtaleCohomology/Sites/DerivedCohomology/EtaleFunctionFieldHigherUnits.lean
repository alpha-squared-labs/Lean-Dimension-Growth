/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldFinitePositive
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisUnitCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveUnitsVanishing

/-! Positive étale unit cohomology of one-variable geometric fields and
higher Kummer cohomology on integral curves, including singular curves.
The field calculation uses finite Galois covers with their actual units. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections
variable (k : Type) [Field k] [IsAlgClosed k]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Hilbert 90, Tsen and finite Galois descent in all positive degrees.
The extension of k(t) need only be algebraic. -/
theorem algebraicFunctionField_etaleUnits_positive (K : Type) [Field K] [Algebra (RatFunc k) K]
    [Algebra.IsAlgebraic (RatFunc k) K] (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of K))) (n+1)) := by
  apply EtaleField.etaleUnits_positive_of_galoisCech K n
  intro E fieldE alg finiteE L fieldL algebraL finiteL galois q _
  let : Algebra (RatFunc k) E := ((algebraMap K E).comp (algebraMap (RatFunc k) K)).toAlgebra
  let : IsScalarTower (RatFunc k) K E := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic (RatFunc k) E := Algebra.IsAlgebraic.trans _ K _
  exact EtaleField.galoisUnitCech_exactAt_of_groupCohomology E L (q+1)
    (FunctionFieldTsen.finite_units_positive k E L q)

/-- Stacks Project, Lemma 59.67.12 (03RG), on the small étale site.
This includes fields that are not finitely generated over the constants. -/
theorem trdegOne_etaleUnits_positive (E : Type) [Field E] [Algebra k E]
    (dim : Algebra.trdeg k E = 1) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of E))) (n+1)) := by
  obtain ⟨a,algebraic⟩ := EtaleField.algebraic_parameter_of_trdeg_one k E dim
  let := a.toRingHom.toAlgebra
  let : Algebra.IsAlgebraic (RatFunc k) E := algebraic
  exact algebraicFunctionField_etaleUnits_positive k E n

theorem rationalFunctionFieldUnitsVanish_positive (i : ℕ) (pos : 0 < i) :
    rationalFunctionFieldUnitsVanish k i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact fun E _ _ _ ↦ algebraicFunctionField_etaleUnits_positive k E n

theorem functionFieldUpperUnitBounds_proved : functionFieldUpperUnitBounds k := by
  intro E field alg finite
  have := algebraicFunctionField_etaleUnits_positive k E 3
  exact ⟨algebraicFunctionField_etaleUnits_positive k E 2,fun x y _ ↦ Subsingleton.elim x y⟩

variable {k} {C : Scheme.{0}} [IsIntegral C] (p : C ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  (dim : topologicalKrullDim C = 1)

include p dim in
/-- All positive higher direct images of generic units vanish on a geometric integral curve. -/
theorem geometricGenericUnits_higherDirectImage (n : ℕ) :
    IsZero ((((etaleBaseChange (genericInclusion C)).sheafPushforwardContinuous AddCommGrpCat.{0}
      C.smallEtaleTopology (Spec C.functionField).smallEtaleTopology).rightDerived (n+1)).obj
      (etaleUnits (Spec C.functionField))) :=
  fieldPoint_units_higherDirectImage_of_extensionFields C.functionField (genericInclusion C) n
    (geometricGenericUnits_etaleField_of_rational p dim (n+1) (rationalFunctionFieldUnitsVanish_positive k _ (by omega)))

include p dim in
/-- On every quasi-compact integral geometric curve, units have zero cohomology from degree two on. -/
theorem geometricCurve_units_H_ge_two [CompactSpace C] (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (etaleUnits C) (n+2)) :=
  geometricCurve_units_vanish_of_fields p dim n (fun i pos _ ↦ rationalFunctionFieldUnitsVanish_positive k i (by omega))

include p dim in
/-- The higher Kummer groups vanish for every invertible finite modulus on the curve. -/
theorem geometricCurve_roots_H_ge_three [CompactSpace C] (m : ℕ)
    (pos : 0 < m) (unit : IsUnit (m : Γ(C,⊤))) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (etaleRoots C m) (n+3)) :=
  geometricCurve_roots_vanish_of_fields p dim m pos unit n (fun i hi _ ↦ rationalFunctionFieldUnitsVanish_positive k i (by omega))

include p dim in
/-- Vanishing with constant coefficients at every binary precision. -/
theorem geometricCurve_binary_H_ge_three [CompactSpace C] (two : IsUnit (2 : Γ(C,⊤))) (d a : ℕ) :
    Subsingleton (ordinaryTwoPowerCohomology C a (d+3)) := by
  apply ordinaryTwoPowerCohomology_of_modTwo
  let e := ((Sheaf.functorH.{0} C.smallEtaleTopology (d+3)).mapIso (etaleModTwoRootsIso C two)).addCommGroupIsoToAddEquiv
  have van := geometricCurve_roots_H_ge_three p dim 2 (by decide) two d
  unfold ordinaryTwoPowerCohomology
  rw [pow_one]
  exact ⟨fun x y ↦ e.injective (van.elim _ _)⟩

end DimensionGrowth.EtaleCompactSections
