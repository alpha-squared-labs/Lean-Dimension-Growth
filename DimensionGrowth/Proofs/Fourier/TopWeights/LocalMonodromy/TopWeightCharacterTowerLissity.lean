/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterTowerDevissage

/-! Finite locally constant precision diagrams at a marked stalk and transport of their arithmetic realizability through isomorphisms. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {W S : Scheme.{0}} [IrreducibleSpace S] (unib : IsGeometricallyUnibranch S) (x : GeometricPoint S)
    {K : Type} [Field K] [Finite K] (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
/-- A lisse finite-precision character-order diagram with finite marked stalks. -/
structure FiniteLissePrecisionAt (F : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) S) : Prop where
  lisse : ∀ d, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) S.smallEtaleTopology (F.obj d)
  finite : ∀ d, Finite (((Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))).obj (F.obj d))
local notation "real" D:arg => isRealizableCharacterTower ι ψ x f (D)
local notation "lf" D:arg => FiniteLissePrecisionAt ι ψ x (D)
local notation "F" => (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))

include unib in
/-- Transport realizability through an actual isomorphism of diagrams, using
its effect on the original geometric stalks. -/
theorem characterTower_realizable_of_iso {U V : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) S} (e : U ≅ V)
    (u : lf U) (v : lf V) (r : real U) : real V := by
  apply isRealizableCharacterTower_of_exact ι ψ unib x f e.hom (0 : V ⟶ U) u.lisse v.lisse u.lisse
    u.finite v.finite u.finite _ r r
  intro d y
  have : AB5OfSize.{0,0} (ModuleCat.{1} (O)) := AlgebraicGeometry.aB5OfSize_moduleCat_of_univLE.{0,1,0} (O)
  have : PreservesFiniteLimits (F) := inferInstance
  have : (F).Additive := Functor.additive_of_preserves_binary_products _
  constructor
  · exact fun _ ↦ ((F).mapIso (e.app d)).toLinearEquiv.surjective y
  · intro _
    simp

end DimensionGrowth.Deligne
