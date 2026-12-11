/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterMonodromyMatrices
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyPadicAction

/-! Continuity of the actual arithmetic monodromy representation, obtained
from finite precision stalks by integral inverse limit then rationalization. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem continuous_orbit_of_joint {G V : Type*} [TopologicalSpace G] [TopologicalSpace V]
    (a : G → V → V) (h : Continuous (fun z : G × V ↦ a z.1 z.2)) (m : V) :
    Continuous (fun g ↦ a g m) :=
  h.comp (f:=fun g ↦ (g,m)) (continuous_id.prodMk continuous_const)

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X : Scheme.{0}} [ConnectedSpace X] (x : GeometricPoint X)
    (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} (characterOrder ι ψ)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "L" => ↥(characterCoefficientField ι ψ)
local notation "Q" => orderToCharacterField ι ψ
local notation "A" => arithmeticMonodromyFraction (Q) x F
local notation "T" => arithmeticMonodromyLimit x F

/-- In any coefficient-field basis and any dyadic basis of the field, the
matrices of the original tower are continuous after restriction of scalars. -/
theorem characterMonodromy_continuousRestriction
    (levels : ∀ m, Finite ((arithmeticMonodromyTower x F).V.obj m))
    {d r : ℕ} (b : Module.Basis (Fin d) ℚ_[2] (L)) (v : Module.Basis (Fin r) (L) (A).V) :
    Continuous (restrictScalarsRep b (monodromyMatrixRepresentation (A) v)) := by
  let D := (arithmeticMonodromyTower x F).V
  let : TopologicalSpace (T).V := towerLimitTopology D
  have : ∀ m, Finite (D.obj m) := levels
  have : T2Space (T).V := towerLimitTopology_t2 D
  have : CompactSpace (T).V := towerLimitTopology_compact D
  have : IsTopologicalAddGroup (T).V := towerLimitTopology_addGroup D
  let : Module ℤ_[2] (T).V := Module.compHom _ (algebraMap ℤ_[2] (O))
  have : ContinuousSMul ℤ_[2] (T).V := towerLimitTopology_continuousSMul (ℓ:=2) D
  exact characterMonodromyMatrices_continuous ι ψ (T)
    (continuous_orbit_of_joint (G:=EtaleFundamentalGroup X x) (V:=(T).V)
      (fun g m ↦ ((T).ρ g).asHom.hom m) (arithmeticMonodromyLimit_continuousAction x F)) b v

end DimensionGrowth.Deligne
