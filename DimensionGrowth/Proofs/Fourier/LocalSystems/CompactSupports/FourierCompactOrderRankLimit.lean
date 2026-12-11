/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks

/-! The compact order rank can be computed from any isomorphic limit module. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
variable {k Ω : Type} [Field k] [Fintype k] [Field Ω]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω))
  (j : CompactificationOf (Over.mk f)) (i : ℤ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)

theorem multiplierCompactOrderRank_of_limitIso
    (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X) {M : ModuleCat.{1} (O)}
    (e : M ≅ limit (T ⋙ DerivedCategory.Plus.singleFunctor _ (0:ℤ) ⋙
      compactlySupportedCohomologyGroup.{0,0} Ω f j (O) i)) :
    multiplierCompactOrderRank ι ψ f j i T = Module.finrank ↥(characterCoefficientField ι ψ) ((rat).obj M) := by
  unfold multiplierCompactOrderRank
  exact ((rat).mapIso e).toLinearEquiv.finrank_eq.symm
end DimensionGrowth.Fourier
