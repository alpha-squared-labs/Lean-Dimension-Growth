/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericUnitsSecondImage
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveHigherKummer

/-! Higher Leray restriction to a curve's actual function field.
Vanishing on étale extension fields up to degree d−1 gives injectivity
in degree d. Tsen and Hilbert 90 supply all conditions in degree three. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}

section Field
variable (K : Type) [Field K]
local notation "S" => Spec (.of K)
local notation "J" => (S).smallEtaleTopology

/-- A test on the actual étale sites of the finite separable extensions. -/
def etaleFieldTest (F : Sheaf (J) Ab) (n : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (v : Spec (.of L) ⟶ S) [Etale v],
    Subsingleton (Sheaf.H.{0} ((schemeCoverRestriction (Scheme.Etale.mk v)).obj F) n)

theorem etaleFieldTest_units (n : ℕ)
    (van : ∀ (L : Type) [Field L] (v : Spec (.of L) ⟶ S) [Etale v],
      Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of L))) n)) :
    etaleFieldTest K (etaleUnits S) n := by
  intro L field v et
  let e := ((Sheaf.functorH.{0} (Spec (.of L)).smallEtaleTopology n).mapIso
    (EtaleField.etaleNeighbourhoodUnitsIso (Scheme.Etale.mk v))).addCommGroupIsoToAddEquiv
  exact ⟨fun x y ↦ e.injective ((van L v).elim _ _)⟩

variable {Y : Scheme.{0}} (j : Spec (.of K) ⟶ Y)
local notation "u" => etaleBaseChange j
local notation "pf" => (u).sheafPushforwardContinuous Ab Y.smallEtaleTopology (J)
local instance : PreservesFiniteLimits (arithmeticPullback j Ab) := pullbackAbelianFiniteLimits j
local instance : PreservesColimitsOfSize.{0,0} (arithmeticPullback j Ab) :=
  ((u).sheafAdjunctionContinuous Ab Y.smallEtaleTopology (J)).leftAdjoint_preservesColimits
local instance : (arithmeticPullback j Ab).Additive :=
  (arithmeticPullback j Ab).additive_of_preserves_binary_products
local instance : PreservesLimitsOfSize.{0,0} (pf) :=
  ((u).sheafAdjunctionContinuous Ab Y.smallEtaleTopology (J)).rightAdjoint_preservesLimits
local instance : (pf).Additive := (pf).additive_of_preserves_binary_products

/-- Pullback to the field and counit on the direct image of the coefficients. -/
def fieldPointHigherEdge (F : Sheaf (J) Ab) (n : ℕ) :
    Sheaf.H.{0} ((pf).obj F) n →+ Sheaf.H.{0} F n :=
  EtaleBrauerLeray.lerayEdge ((u).sheafAdjunctionContinuous Ab Y.smallEtaleTopology (J))
    (arithmeticPullbackConstant Ab j (AddCommGrpCat.of (ULift.{0} ℤ))).inv F n

theorem fieldPointHigherEdge_injective (F : Sheaf (J) Ab) (n : ℕ)
    (van : ∀ q, q+1 < n → etaleFieldTest K F (q+1)) :
    Function.Injective (fieldPointHigherEdge K j F n) := by
  induction n generalizing F with
  | zero => exact (EtaleBrauerLeray.lerayEdge_zero_bijective _ _ _).1
  | succ n ih =>
    cases n with
    | zero => exact EtaleBrauerLeray.lerayEdge_one_injective _ _ _
    | succ n =>
      let A := ShortComplex.cokernelSequence (Injective.ι F)
      have ex : A.ShortExact := TauCeti.cokernelSequence_shortExact _
      have : Mono A.f := ex.mono_f
      have : Injective A.X₂ := inferInstanceAs (Injective (Injective.under F))
      have image : (A.map (pf)).ShortExact :=
        { exact := ex.exact.map_of_mono_of_preservesKernel (pf) inferInstance inferInstance
          mono_f := inferInstanceAs (Mono ((pf).map A.f))
          epi_g := fieldPoint_pushforward_epi_of_extensionFields K j ex (van 0 (by omega)) }
      apply EtaleBrauerLeray.lerayEdge_succ_injective _ _ ex image
      · exact fun z ↦ ⟨0,Subsingleton.elim _ _⟩
      · apply ih
        intro q hq L field v et
        exact fieldEtale_injectiveQuotient_vanishing K (Scheme.Etale.mk v) ex q
          (van (q+1) (by omega) L v)

end Field

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C]
  (p : C ⟶ Spec (.of k)) [LocallyOfFiniteType p] (dim : topologicalKrullDim C = 1)
local notation "K" => C.functionField
local notation "η" => genericInclusion C
local notation "Gm" => etaleUnits (Spec K)

include p dim in
private theorem geometricGenericUnits_lowTests (q : ℕ) (hq : q+1 < 3) :
    etaleFieldTest K Gm (q+1) := by
  apply etaleFieldTest_units
  intro L field v et
  have : q ≤ 1 := by omega
  interval_cases q
  · exact EtaleField.etaleUnits_H1_subsingleton L
  · exact geometricGenericUnits_etaleField_H2 p dim L v

include p dim in
/-- Tsen on all finite extensions makes the degree-three edge map injective. -/
theorem geometricGenericUnits_thirdEdge_injective :
    Function.Injective (fieldPointHigherEdge K (η) Gm 3) :=
  fieldPointHigherEdge_injective _ _ _ _ (geometricGenericUnits_lowTests p dim)

include p dim in
/-- The `Claim.topDegreeTwists` curve has zero third and fourth mod-two cohomology if H³ of
units vanishes on each étale extension field and H⁴ of units has no
two-torsion on the function field itself. -/
theorem geometricCurve_modTwo_three_four_of_field [CompactSpace C] (two : IsUnit (2 : Γ(C,⊤)))
    (third : ∀ (L : Type) [Field L] (v : Spec (.of L) ⟶ Spec K) [Etale v],
      Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of L))) 3))
    (fourth : Function.Injective (nsmulAddMonoidHom (α := Sheaf.H.{0} Gm 4) 2)) :
    Subsingleton (ordinaryTwoPowerCohomology C 1 3) ∧ Subsingleton (ordinaryTwoPowerCohomology C 1 4) := by
  apply (geometricCurve_modTwo_three_four_iff p dim two).2
  have : Subsingleton (Sheaf.H.{0} Gm 3) := third K (𝟙 _)
  have : Subsingleton (genericUnitsCohomology C 3) := (geometricGenericUnits_thirdEdge_injective p dim).subsingleton
  refine ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩,?_⟩
  let e := fieldPointHigherEdge K (η) Gm 4
  have inj : Function.Injective e := by
    apply fieldPointHigherEdge_injective
    intro q hq
    by_cases h : q+1 < 3
    · exact geometricGenericUnits_lowTests p dim q h
    · have eq : q+1=3 := by omega
      rw [eq]
      exact etaleFieldTest_units K 3 third
  intro x y eq
  apply inj
  apply fourth
  exact (map_nsmul e 2 x).symm.trans ((congrArg e eq).trans (map_nsmul e 2 y))

/-- A degree of actual étale unit cohomology, uniformly for finite extensions of k(t). -/
def rationalFunctionFieldUnitsVanish (k : Type) [Field k] (i : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E],
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of E))) i)

include p dim in
omit [IsAlgClosed k] in
/-- An étale field above the generic point is finite over a rational parameter field. -/
theorem geometricGenericUnits_etaleField_of_rational (n : ℕ) (van : rationalFunctionFieldUnitsVanish k n)
    (E : Type) [Field E] (v : Spec (.of E) ⟶ Spec K) [Etale v] :
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of E))) n) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective v
  let : Algebra K E := φ.hom.toAlgebra
  have : Algebra.FiniteType K E := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    (inferInstance : LocallyOfFiniteType (Spec.map φ))
  have : FiniteDimensional K E := finite_of_finite_type_of_isJacobsonRing K E
  obtain ⟨a,_,fin⟩ := EtaleField.geometricFunctionField_finite_parameter p dim
  let := a.toAlgebra
  let : FiniteDimensional (RatFunc k) K := fin
  let : Algebra (RatFunc k) E := (φ.hom.comp a).toAlgebra
  let : IsScalarTower (RatFunc k) K E := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (RatFunc k) E := Module.Finite.trans K E
  exact van E

/-- The two field statements used on the generic points of the smooth
proper curves and their finite étale extension fields. -/
def functionFieldUpperUnitBounds (k : Type) [Field k] : Prop :=
  ∀ (L : Type) [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L],
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of L))) 3) ∧
    Function.Injective (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits (Spec (.of L))) 4) 2)

/-- The function field and all its étale extension fields are finite over the same rational parameter field. -/
theorem geometricCurve_modTwo_three_four_of_finiteExtensions {k : Type} [Field k] [IsAlgClosed k]
    {C : Scheme.{0}} [IsIntegral C] [CompactSpace C] (p : C ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim C = 1) (two : IsUnit (2 : Γ(C,⊤))) (fields : functionFieldUpperUnitBounds k) :
    Subsingleton (ordinaryTwoPowerCohomology C 1 3) ∧ Subsingleton (ordinaryTwoPowerCohomology C 1 4) := by
  obtain ⟨a, _, fin⟩ := EtaleField.geometricFunctionField_finite_parameter p dim
  let := a.toAlgebra
  let : FiniteDimensional (RatFunc k) C.functionField := fin
  apply geometricCurve_modTwo_three_four_of_field p dim two _ (fields C.functionField).2
  exact geometricGenericUnits_etaleField_of_rational p dim 3 (fun E _ _ _ ↦ (fields E).1)

end DimensionGrowth.EtaleCompactSections
