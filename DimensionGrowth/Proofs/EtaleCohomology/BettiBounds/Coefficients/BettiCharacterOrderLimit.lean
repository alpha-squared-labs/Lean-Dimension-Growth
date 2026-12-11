/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterOrder
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiSplitCoefficientChange
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoordinateRanks

/-! Specialization of the compact tower through the integral algebra of
character values. The integral quotient commutes with the inverse limit. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "ι₀" => (characterOrder ι ψ).val.toRingHom
local notation "E" => ModuleCat.extendScalars.{0,0,0} (π)

theorem characterOrder_preservesLimit (odd : ringChar k ≠ 2) {J : Type*} [Category* J]
    (D : J ⥤ ModuleCat.{0} (Integral k)) : PreservesLimit D (E) := by
  obtain ⟨s,hs⟩ := characterOrder_linearSection ι ψ odd
  exact splitCoefficient_preservesLimit (π) s hs D

def characterOrderLimitIso (odd : ringChar k ≠ 2) (D : ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k)) :
    (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit D) ≅
      (ModuleCat.extendScalars.{0,0,0} (ι₀)).obj (limit (D ⋙ (E))) := by
  have := characterOrder_preservesLimit ι ψ odd D
  rw [← characterOrder_specialize ι ψ]
  exact (ModuleCat.extendScalarsComp (π) (ι₀)).app (limit D) ≪≫
    (ModuleCat.extendScalars (ι₀)).mapIso (preservesLimitIso (E) D)

theorem compactTowerRank_order {V X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j]
    (T : ℕᵒᵖ ⥤ ModSheaf V (Integral k)) (d : ℕ) (odd : ringChar k ≠ 2) :
    compactTowerRank j T ι ψ d =
      Module.finrank Coeff ((ModuleCat.extendScalars (ι₀)).obj
        (limit ((T ⋙ fourierCompactModuleFunctor j (Λ) d) ⋙ (E)))) :=
  (characterOrderLimitIso ι ψ odd _).toLinearEquiv.finrank_eq

end DimensionGrowth.BettiPhaseGraph
