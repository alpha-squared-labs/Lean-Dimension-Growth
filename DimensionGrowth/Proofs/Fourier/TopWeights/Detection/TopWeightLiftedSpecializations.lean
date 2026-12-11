/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightStrictLocalSpecialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.Specialization

/-! Descent of geometric points and of all pointed specialization arrows
from a separable algebraic extension of the parameter field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem ofPoint_point {B : BigEtaleSite.{0}} {X : Scheme.{0}} {hX : B.Contains X} {x : GeometricPoint X}
    (τ : GeometricSpecialization B X hX x) : GeometricSpecialization.ofPoint B X hX x τ.point = τ := by
  rcases τ with ⟨⟨κ,t⟩,v,h⟩
  change Spec (.of κ) ⟶ strictHenselization B X hX x at v
  change v ≫ strictHenselizationToBase B X hX x = t at h
  subst t
  rfl

variable (B : BigEtaleSite.{0}) {X Y : B.Scheme} (b : Y ⟶ X)
local notation "β" => B.inclusion.map b
local notation "x₀" y:arg => GeometricPoint.map y (β)
local notation "H₀" y:arg => strictHenselization B X.obj X.property (x₀ y)
local notation "π" y:arg => strictHenselizationToBase B X.obj X.property (x₀ y)
local notation "p₀" y:arg => geometricPointToStrictHenselization B X.obj X.property (x₀ y)
local notation "sq" y:arg => strictHenselizationSquareMap B Y.property X.property (β) y
local notation "w" y:arg => strictHenselizationSquareMap_comp B Y.property X.property (β) y

/-- For a weakly étale map and any chosen geometric lift, every
specialization of its image lifts with the exact original target point
and morphism into the arithmetic strict localization. -/
theorem weaklyEtale_specialization_surjective [WeaklyEtale (B.inclusion.map b)] (y : GeometricPoint Y.obj) :
    Function.Surjective (fun σ : GeometricSpecialization B Y.obj Y.property y ↦ σ.map b (sq y) (w y)) := by
  obtain ⟨v,⟨hv,mark⟩,_⟩ := exists_lift_of_strictlyHenselian_of_weaklyEtale (β) (π y) (p₀ y)
    (geometricPointToStrictHenselization_closedPoint B X.obj X.property (x₀ y)) y.hom
    (geometricPointToStrictHenselization_comp B X.obj X.property (x₀ y)).symm
  intro τ
  obtain ⟨t,ht⟩ := strictParameter_liftSpecializationPoint B X.property Y.property (β) y v hv mark τ.point
  refine ⟨GeometricSpecialization.ofPoint B Y.obj Y.property y t,?_⟩
  apply (Function.LeftInverse.injective (fun σ ↦ ofPoint_point σ))
  exact ht

section Field
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsSeparable K Ω]
    {S V : Scheme.{0}} {f : S ⟶ Spec (.of K)} {h : V ⟶ S} {g : V ⟶ Spec (.of Ω)}
    (base : IsPullback h g f (Spec.algebraMap K Ω))
include base in
/-- Every geometric point lifts with its original separably closed field. -/
theorem separableParameter_points_surjective : Function.Surjective (fun y : GeometricPoint V ↦ y.map h) := by
  intro s
  let B₀ := BigEtaleSite.containing S
  let inc := BigEtaleSite.contains_containing S
  let p := geometricPointToStrictHenselization B₀ S inc s
  obtain ⟨v,hv⟩ := strictParameter_geometricLift base B₀ inc s
  refine ⟨⟨s.residueField,p ≫ v⟩,?_⟩
  have eq : (p ≫ v) ≫ h = s.hom := by rw [Category.assoc,hv,geometricPointToStrictHenselization_comp]
  exact congrArg (fun t : s.source ⟶ S ↦ (⟨s.residueField,t⟩ : GeometricPoint S)) eq

include base in
/-- The same cartesian projection is weakly étale in arbitrary dimension. -/
theorem separableParameter_weaklyEtale : WeaklyEtale h := by
  have we : Algebra.WeaklyEtale K Ω := Algebra.weaklyEtale_of_ind_etale (by
    rw [StacksDraft.indEtale_iff]
    exact ind_etale_of_isSeparable K Ω)
  have we' : WeaklyEtale (Spec.algebraMap K Ω) := (weaklyEtale_specMap_iff _).mpr (by
    convert we
    exact Algebra.algebra_ext _ _ fun _ ↦ rfl)
  exact MorphismProperty.of_isPullback (P:=@WeaklyEtale) base.flip we'
end Field

end DimensionGrowth.Deligne
