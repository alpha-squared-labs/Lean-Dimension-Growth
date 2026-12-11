/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightLiftedSpecializations
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightModuleSpecialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SpecializationFiniteTypeLocallyConstantModuleConverse

/-! Finite type local constancy descends from a separable algebraic extension
of the field of parameters. The criterion applies to the given arithmetic
sheaf on the whole chart. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
attribute [local instance] SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Bounded
variable (B : BigEtaleSite.{0}) {X Y : B.Scheme} [NoetherianSpace X.obj] (b : Y ⟶ X)
    [WeaklyEtale (B.inclusion.map b)] (R : Type) [CommRing R] [IsNoetherianRing R]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} R))
local notation "β" => B.inclusion.map b
local notation "pulled" => ((AlgebraicGeometry.smallEtaleBaseChange B b).sheafPullback (ModuleCat.{1} R)
  (SmallEtale.topology B X.obj X.property) (SmallEtale.topology B Y.obj Y.property)).obj F

/-- The geometric-point and specialization tests of Stacks 0GKC descend
through a weakly étale chart lifting all geometric points. -/
theorem weaklyEtale_lisseDescent
    (surj : Function.Surjective (fun y : GeometricPoint Y.obj ↦ y.map (β)))
    (lc : IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} (SmallEtale.topology B Y.obj Y.property) R (pulled)) :
    IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} (SmallEtale.topology B X.obj X.property) R F := by
  apply (isFiniteTypeLocallyConstantModuleSheaf_iff_isFG_etaleStalk_and_bijective B X.obj X.property R
    (fun V _ ↦ by
      have : NoetherianSpace V := Topology.IsEmbedding.subtypeVal.noetherianSpace
      exact NoetherianSpace.finite_irreducibleComponents) F).2
  constructor
  · intro x
    obtain ⟨y,rfl⟩ := surj x
    exact isFG_stalk_of_locallyConstantPullback B b y R F lc
  · intro x
    obtain ⟨y,rfl⟩ := surj x
    intro τ
    obtain ⟨σ,rfl⟩ := weaklyEtale_specialization_surjective B b y τ
    exact bijective_specialization_of_locallyConstantPullback B b y σ
      (strictHenselizationSquareMap B Y.property X.property (β) y)
      (strictHenselizationSquareMap_comp B Y.property X.property (β) y)
      (geometricPointToStrictHenselization_strictHenselizationSquareMap B Y.property X.property (β) y) R F lc
end Bounded

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsSeparable K Ω]
    {X Y : Scheme.{0}} [NoetherianSpace X] {f : X ⟶ Spec (.of K)} {b : Y ⟶ X} {g : Y ⟶ Spec (.of Ω)}
    (sq : IsPullback b g f (Spec.algebraMap K Ω)) (R : Type) [CommRing R] [IsNoetherianRing R]
    (F : EtaleModules.{0,0} R X)
include sq in
/-- Local constancy of the original arithmetic sheaf follows from local
constancy after extending the parameter field, at the same coefficient ring. -/
theorem separableParameter_lisseDescent
    (lc : IsFiniteTypeLocallyConstant R Y.smallEtaleTopology ((etaleModuleInverseImage R b).obj F)) :
    IsFiniteTypeLocallyConstant R X.smallEtaleTopology F := by
  let B := BigEtaleSite.ofSet ({X,Y} : Set Scheme.{0})
  have hX : B.Contains X := BigEtaleSite.contains_ofSet _ (Set.mem_insert _ _)
  have hY : B.Contains Y := BigEtaleSite.contains_ofSet _ (Set.mem_insert_of_mem _ rfl)
  let b' : B.obj Y hY ⟶ B.obj X hX := ObjectProperty.homMk b
  have : WeaklyEtale (B.inclusion.map b') := separableParameter_weaklyEtale sq
  have h := (isFiniteTypeLocallyConstant_sheafPullback_etaleModuleToBoundedSite_iff R B b' F).2 lc
  apply (isFiniteTypeLocallyConstantModuleSheaf_etaleModuleToBoundedSite_iff R B hX F).1
  exact weaklyEtale_lisseDescent B b' R _ (separableParameter_points_surjective sq) h

end DimensionGrowth.Deligne
