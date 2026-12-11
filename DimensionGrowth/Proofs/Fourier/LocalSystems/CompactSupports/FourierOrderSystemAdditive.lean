/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderSystemSupport
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierSystemAdditive

/-! Addition of compatible maps on the original order and additivity of
the normalized transform restricted to the bounded and middle systems. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (B : BigEtaleSite.{0})
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "A" n:arg => characterOrderLevel ι ψ (n+1)
local notation "P" n:arg => vectorBoundedConstructible k m (A n)
local notation "T" n:arg => normalizedVectorTransform k m (A n) (originalOrderCharacter ι ψ n) B (fourierOriginLift k) j
local notation "F" n:arg => boundedConstructibleVectorTransform k m (A n) (originalOrderCharacter ι ψ n) B (fourierOriginLift k) j
local notation "G" => originalOrderSystemTransform k m B ι ψ j

instance originalOrderBoundedRestrict_additive {r t : ℕ} (h : r ≤ t) : (originalOrderBoundedRestrict k m ι ψ h).Additive where
  map_add {X Y f g} := by
    apply (P t).ι.map_injective
    exact ((etaleModuleRestrictScalars (originalOrderReduce ι ψ h) _).mapDerivedCategoryPlus).map_add

instance originalOrderBoundedTransform_additive (n : ℕ) : (F n).Additive := by
  let χ := originalOrderCharacter ι ψ n
  let o := fourierOriginLift k
  let ex := fourierVectorKernel_exact k m (A n) χ B o
  have := ex.1
  have := ex.2.1
  have := ex.2.2
  have : (T n).Additive := by
    unfold normalizedVectorTransform fourierVectorIntegral integralTransform etaleModuleDerivedTensorRight
    infer_instance
  exact ⟨fun {X Y f g} ↦ (P n).ι.map_injective ((T n).map_add (f := f.hom) (g := g.hom))⟩

instance originalOrderSystemTransform_additive : (G).Additive := by
  unfold originalOrderSystemTransform
  infer_instance

instance originalOrderBoundedEquivalence_additive : (originalOrderBoundedUniversalEquivalence k m B ι ψ j odd nt).functor.Additive where
  map_add {_ _ f g} := (boundedUniversalOrderSystems k m ι ψ).ι.map_injective ((G).map_add (f := f.hom) (g := g.hom))

instance originalOrderMiddleEquivalence_additive : (originalOrderMiddleSystemEquivalence k m B ι ψ j odd nt).functor.Additive where
  map_add {_ _ f g} := (originalOrderMiddleSystems k m ι ψ).ι.map_injective ((G).map_add (f := f.hom) (g := g.hom))

end DimensionGrowth.Fourier
