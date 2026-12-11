/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierDecompositionBranchDifferent
public import StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.InvariantRing
import all StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.DecompositionTower

/-! A branch of an arbitrary intermediate field in a finite Galois normalization of
a DVR and its decomposition-group model. -/
public noncomputable section
namespace DimensionGrowth.Fourier
namespace NormalizationBranch
open IsDedekindDomain
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
 [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L]
 [FiniteDimensional K L] [IsGalois K L] [Algebra A L] [IsScalarTower A K L]

local notation "B" => integralClosure A L
local notation "G" => Gal(L/K)
local instance normalizationBranchAction : MulSemiringAction G B :=
  IsIntegralClosure.MulSemiringAction A K L B
local instance normalizationBranchCommutes : SMulCommClass G A B :=
  IsDiscreteValuationRing.smulCommClass_integralClosure A K L B
local notation "Fix" H:arg => FixedPoints.subalgebra A B H

private theorem subgroup_normal (H : Subgroup G) :
    IsDedekindDomain (Fix H) ∧ Module.Finite A (Fix H) :=
  IsDiscreteValuationRing.fixedPoints_isDedekindDomain_and_finite A K L H

private def inclusion {H D : Subgroup G} (h : H ≤ D) : Fix D →ₐ[A] Fix H :=
  Subalgebra.inclusion (fun _ hx g ↦ hx ⟨g.val,h g.property⟩)

omit [IsDiscreteValuationRing A] in
private theorem torsionFree_inclusion {H D : Subgroup G} (h : H ≤ D) :
    let := (inclusion A K L h).toAlgebra
    Module.IsTorsionFree (Fix D) (Fix H) := by
  let := (inclusion A K L h).toAlgebra
  have : FaithfulSMul (Fix D) (Fix H) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (fun x y hxy ↦ Subtype.ext (congrArg (fun z : Fix H ↦ (z:B)) hxy))
  exact FaithfulSMul.to_isTorsionFree _ _

/-- Local different and ramification index of the normalization in the intermediate
field fixed by H. -/
def original (m : Ideal B) (H : Subgroup G) : ℕ × ℕ :=
  let := (subgroup_normal A K L H).1
  haveI : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  haveI : Module.IsTorsionFree A B := Module.IsTorsionFree.of_faithfulSMul B A L
  haveI : Module.IsTorsionFree A (Fix H) := Module.IsTorsionFree.of_faithfulSMul (Fix H) A B
  (multiplicity (m.under (Fix H)) (differentIdeal A (Fix H)), (m.under (Fix H)).ramificationIdx A)

/-- The two invariants of the tower of fixed normalization rings for J ≤ D. -/
def inDecomposition (m : Ideal B) {J D : Subgroup G} (h : J ≤ D) : ℕ × ℕ :=
  let := (subgroup_normal A K L J).1
  let := (subgroup_normal A K L D).1
  let := (inclusion A K L h).toAlgebra
  let := torsionFree_inclusion A K L h
  (multiplicity (m.under (Fix J)) (differentIdeal (Fix D) (Fix J)),
    (m.under (Fix J)).ramificationIdx (Fix D))

omit [IsDomain A] [IsDiscreteValuationRing A] [FiniteDimensional K L] in
/-- The stabilizer inside any subgroup H maps into the original decomposition group. -/
theorem stabilizer_map_le (m : Ideal B) (H : Subgroup G) :
    (MulAction.stabilizer H m).map H.subtype ≤ MulAction.stabilizer G m := by
  rintro _ ⟨g,hg,rfl⟩
  exact hg

/-- Both invariants at the actual branch of the H-fixed field agree with those at
the J-fixed branch over the decomposition field, J the stabilizer in H. -/
theorem original_eq_inDecomposition (m : Ideal B) [m.IsPrime] (hm : m ≠ ⊥)
    (H : Subgroup G) :
    original A K L m H = inDecomposition A K L m (stabilizer_map_le A K L m H) := by
  let D := MulAction.stabilizer G m
  let S := MulAction.stabilizer H m
  let J := S.map H.subtype
  have hD : J ≤ D := stabilizer_map_le A K L m H
  have hH : J ≤ H := by rintro _ ⟨g,_,rfl⟩; exact g.property
  let := (inclusion A K L hD).toAlgebra
  let := (inclusion A K L hH).toAlgebra
  have : IsScalarTower A (Fix D) (Fix J) := .of_algebraMap_eq fun a ↦ rfl
  have : IsScalarTower A (Fix H) (Fix J) := .of_algebraMap_eq fun a ↦ rfl
  have : IsScalarTower (Fix D) (Fix J) B := .of_algebraMap_eq fun a ↦ rfl
  have : IsScalarTower (Fix H) (Fix J) B := .of_algebraMap_eq fun a ↦ rfl
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  have : Module.IsTorsionFree A B := Module.IsTorsionFree.of_faithfulSMul B A L
  have : IsGaloisGroup G A B := IsGaloisGroup.of_isFractionRing G A B K L
  obtain ⟨_,_⟩ := subgroup_normal A K L H
  obtain ⟨_,_⟩ := subgroup_normal A K L D
  obtain ⟨_,_⟩ := subgroup_normal A K L J
  have : Module.Finite (Fix H) (Fix J) := Module.Finite.of_restrictScalars_finite A _ _
  have : Module.Finite (Fix D) (Fix J) := Module.Finite.of_restrictScalars_finite A _ _
  have : Module.Finite (Fix J) B := Module.Finite.of_restrictScalars_finite A _ _
  have : Module.IsTorsionFree A (Fix H) := Module.IsTorsionFree.of_faithfulSMul (Fix H) A B
  have : Module.IsTorsionFree A (Fix D) := Module.IsTorsionFree.of_faithfulSMul (Fix D) A B
  have := torsionFree_inclusion A K L hD
  have := torsionFree_inclusion A K L hH
  have : IsGaloisGroup (MulAction.stabilizer H m) (Fix J) B :=
    IsDiscreteValuationRing.isGaloisGroup_of_map_subtype _ _ S
  have : Algebra.IsSeparable (FractionRing A) (FractionRing (↥B)) := by
    let := IsFractionRing.mulSemiringAction G (↥B) (FractionRing (↥B))
    have := IsGaloisGroup.isGalois G (FractionRing A) (FractionRing (↥B))
    infer_instance
  let Q : HeightOneSpectrum B := ⟨m,inferInstance,hm⟩
  obtain ⟨hd,he⟩ := intermediateBranch_different_index A (Fix H) (Fix D) (Fix J) (↥B) G Q H
  exact Prod.ext hd he


omit [IsDiscreteValuationRing A] in
/-- The intermediate ring used to measure the original different is the integral
closure in the actual fixed field. The equivalence commutes with inclusion in L. -/
theorem exists_fixedFieldNormalizationEquiv (H : Subgroup G) :
    ∃ e : (Fix H) ≃ₐ[A] integralClosure A (IntermediateField.fixedField H),
      ∀ b, (((e b : integralClosure A (IntermediateField.fixedField H)) :
         IntermediateField.fixedField H) : L) = ((b : B) : L) := by
  let C := Fix H
  let F := IntermediateField.fixedField H
  obtain ⟨j,hj,hint⟩ := IsDiscreteValuationRing.exists_isIntegralClosure_fixedPoints A K L (↥B) H
  let := j.toAlgebra
  have : IsIntegralClosure C A F := hint
  have : IsScalarTower A C F := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  refine ⟨IsIntegralClosure.equiv A C F (integralClosure A F), fun b ↦ ?_⟩
  have h := IsIntegralClosure.algebraMap_equiv A C F (integralClosure A F) b
  exact (congrArg (fun z : F ↦ (z:L)) h).trans (hj b)

end NormalizationBranch
end DimensionGrowth.Fourier
