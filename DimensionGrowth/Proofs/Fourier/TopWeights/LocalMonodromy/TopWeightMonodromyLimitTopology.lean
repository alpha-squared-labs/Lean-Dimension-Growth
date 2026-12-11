/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyFractionAction

/-! The inverse-limit topology on an actual tower of coefficient modules,
and the compatible action on the integral monodromy stalk. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ModuleCat.hasLimitsOfSize

variable {R : Type} [CommRing R] (D : ℕᵒᵖ ⥤ ModuleCat.{1} R)

/-- The initial topology for the projections to the discrete precision modules. -/
@[expose, instance_reducible] def towerLimitTopology : TopologicalSpace (limit D : ModuleCat.{1} R) :=
  .induced (fun v j ↦ (limit.π D j).hom v) (@Pi.topologicalSpace _ _ fun _ ↦ ⊥)

local instance limTopology : TopologicalSpace (limit D : ModuleCat.{1} R) := towerLimitTopology D
local instance levelTopology (j : ℕᵒᵖ) : TopologicalSpace (D.obj j) := ⊥
local instance levelDiscrete (j : ℕᵒᵖ) : DiscreteTopology (D.obj j) := ⟨rfl⟩

/-- Continuity into the integral stalk can be checked at each precision. -/
theorem towerLimitTopology_continuous_iff {Y : Type*} [TopologicalSpace Y] (f : Y → (limit D : ModuleCat.{1} R)) :
    Continuous f ↔ ∀ j, Continuous fun y ↦ (limit.π D j).hom (f y) :=
  continuous_induced_rng.trans continuous_pi_iff

private theorem isClosedEmbedding_towerProjections :
    Topology.IsClosedEmbedding (fun (v : (limit D : ModuleCat.{1} R)) j ↦ (limit.π D j).hom v) := by
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget (ModuleCat.{1} R)) (limit.isLimit D))
  refine ⟨⟨⟨rfl⟩, Subtype.val_injective.comp e.injective⟩,?_⟩
  have hr : Set.range (fun (v : (limit D : ModuleCat.{1} R)) j ↦ (limit.π D j).hom v) = (D ⋙ forget _).sections := by
    change Set.range (fun v ↦ (e v).val) = _
    rw [← Function.comp_def,Set.range_comp,e.surjective.range_eq,Set.image_univ,Subtype.range_coe]
  rw [hr]
  change IsClosed {s : ∀ j, D.obj j | ∀ j k (f : j ⟶ k), (D.map f).hom (s j) = s k}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_iInter fun f ↦
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply k)

/-- The inverse-limit topology is Hausdorff. -/
theorem towerLimitTopology_t2 : T2Space (limit D : ModuleCat.{1} R) :=
  (isClosedEmbedding_towerProjections D).isEmbedding.t2Space

/-- A tower of finite discrete modules has compact inverse limit. -/
theorem towerLimitTopology_compact [∀ j, Finite (D.obj j)] : CompactSpace (limit D : ModuleCat.{1} R) :=
  (isClosedEmbedding_towerProjections D).compactSpace

/-- Addition and inversion on the inverse limit are continuous. -/
theorem towerLimitTopology_addGroup : IsTopologicalAddGroup (limit D : ModuleCat.{1} R) :=
  Topology.IsInducing.isTopologicalAddGroup
    (AddMonoidHom.pi (fun j ↦ (limit.π D j).hom.toAddMonoidHom)) ⟨rfl⟩

variable {X : Scheme.{0}} [ConnectedSpace X] (x : GeometricPoint X)
    (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} R))
open scoped Stacks.DiscreteModuleTopology

/-- The integral arithmetic action is jointly continuous in the fundamental
group and the vector of the inverse-limit stalk. -/
theorem arithmeticMonodromyLimit_continuousAction :
    letI : TopologicalSpace (arithmeticMonodromyLimit x F).V := towerLimitTopology (arithmeticMonodromyTower x F).V
    Continuous fun z : EtaleFundamentalGroup X x × (arithmeticMonodromyLimit x F).V ↦
      ((arithmeticMonodromyLimit x F).ρ z.1).asHom.hom z.2 := by
  let T := arithmeticMonodromyTower x F
  let : TopologicalSpace (arithmeticMonodromyLimit x F).V := towerLimitTopology T.V
  apply (towerLimitTopology_continuous_iff T.V _).mpr
  intro m
  have proj : Continuous fun v : (arithmeticMonodromyLimit x F).V ↦ (limit.π T.V m).hom v :=
    (towerLimitTopology_continuous_iff T.V _).mp continuous_id m
  have act := (Action.isContinuous_def _).mp (monodromyAction_isContinuous (x := x) (F.obj m).obj)
  exact (act.comp (continuous_fst.prodMk (proj.comp continuous_snd))).congr
    fun z ↦ (ConcreteCategory.congr_hom (arithmeticMonodromyLimit_projection x F z.1 m) z.2).symm

end DimensionGrowth.Deligne
