/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.CategoryTheory.Sites.Point.UniverseChange

import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationDualFibres
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.PointFiber
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyConstantTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationLevelPairingPerfect
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleFlatTensorExact
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.RingTheory.LocalRing.Module

/-! Local freeness of the original geometric finite-level coefficient sheaves
used in smooth-divisor purity. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Matrix
namespace DimensionGrowth.BettiPhaseGraph

attribute [local instance] moduleCat_hasLimitsOfSize etaleModules_preservesFilteredColimits_forget
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

local instance chartSheafify (Λ : Type) [CommRing Λ] (X : Scheme.{0}) (U : X.Etale) :
    HasSheafify (X.smallEtaleTopology.over U) (ModuleCat.{1} Λ) :=
  Stacks.ConstantSheaf.hasSheafify_moduleCat.{1,0,0,1} (X.smallEtaleTopology.over U) Λ

/-- A lisse sheaf of finite type over a local ring is locally free of finite
rank if its geometric stalks are flat. Empty members of a trivializing
cover can be discarded. -/
theorem finiteFreeLocalModels {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {X : Scheme.{0}}
    (F : EtaleModules.{0,0} Λ X)
    (lisse : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology F)
    (flat : ∀ s : GeometricPoint X, Module.Flat Λ
      (((Scheme.pointSmallEtale s.hom).ulift.{1}).sheafFiber (A := ModuleCat.{1} Λ) |>.obj F)) :
    Stacks.ConstantSheaf.IsLocallyConstantWith Λ X.smallEtaleTopology
      (fun E ↦ Module.Free Λ E ∧ Module.Finite Λ E) F := by
  classical
  let _ (U : X.Etale) : HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{1} Λ) := by
    have := Stacks.ConstantSheaf.hasSheafify_moduleCat.{1,0,0,1} (X.smallEtaleTopology.over U) Λ
    infer_instance
  let _ (U : X.Etale) : (X.smallEtaleTopology.over U).WEqualsLocallyBijective (ModuleCat.{1} Λ) :=
    Stacks.ConstantSheaf.wEqualsLocallyBijective_moduleCat.{0,1,1,0} _ _
  intro U
  obtain ⟨I,V,f,cover,triv⟩ := lisse U
  let I' := {a : I // Nonempty (V a).left}
  refine ⟨I',fun a ↦ V a.val,fun a ↦ f a.val,?_,?_⟩
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).2
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨a,y,hy⟩ := Set.mem_iUnion.1
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).1 cover ▸ Set.mem_univ x)
    exact Set.mem_iUnion.2 ⟨⟨a,⟨y⟩⟩,y,hy⟩
  · intro a
    obtain ⟨E,finite,⟨e⟩⟩ := triv a.val
    let t := geometricPointAt (V a.val).left a.property.some
    let s : GeometricPoint X := t.map (V a.val).hom
    let Φ := (Scheme.pointSmallEtale s.hom).ulift.{1}
    let y : Φ.fiber.obj (V a.val) := ⟨Over.homMk t.hom rfl⟩
    let equiv := (Stacks.ConstantSheaf.sheafFiberIsoOfConstantOver Φ y F E e).toLinearEquiv
    have : Module.Finite Λ E := (ModuleCat.isFG_iff _).1 finite
    have : Module.Flat Λ ((Φ.sheafFiber (A := ModuleCat.{1} Λ)).obj F) := flat s
    have : Module.Flat Λ E := Module.Flat.of_linearEquiv equiv.symm
    exact ⟨E,⟨Module.free_of_flat_of_isLocalRing,inferInstance⟩,⟨e⟩⟩

variable (B : BigEtaleSite.{0}) (S : B.Scheme) [ConnectedSpace S.obj] [IsNoetherian S.obj]
    (x : GeometricPoint S.obj) {r : ℕ} (ρ : EtaleFundamentalGroup S.obj x →* GL (Fin r) ℤ_[2]) (hρ : Continuous ρ)
    [∀ (n : ℕ) (U V : B.Scheme) (g : V ⟶ U),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
        (SmallEtale.topology B U.obj U.property) (SmallEtale.topology B V.obj V.property)).IsRightAdjoint]
local notation "F" => representationLAdicSheaf B S x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B S x) ρ hρ
local notation "Λ" n:arg => ZMod (2^(n+1))

/-- Pulling back any level of the integral representation to a geometric
chart, including the universal family, gives locally free finite coefficients. -/
theorem geometricRepresentationLevel_locallyFree {X : Scheme.{0}} (a : X ⟶ S.obj) (n : ℕ) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (Λ n) X.smallEtaleTopology
      (fun E ↦ Module.Free (Λ n) E ∧ Module.Finite (Λ n) E)
      ((etaleModuleInverseImage.{0,0} (Λ n) a).obj (LAdicSheaf.etaleLevel B S 2 (F) n)) := by
  apply isLocallyConstantWith_inverseImage
  apply finiteFreeLocalModels _ (isFiniteTypeLocallyConstant_etaleLevel_representationLAdicSheaf B S x ρ hρ n)
  intro s
  exact flat_sheafFiber_ulift_of_flat _ _ _ (flat_sheafFiber_of_powExact _
    (powExact_etaleLevel_representationLAdicSheaf B S x ρ hρ n) s.hom)

end DimensionGrowth.BettiPhaseGraph
