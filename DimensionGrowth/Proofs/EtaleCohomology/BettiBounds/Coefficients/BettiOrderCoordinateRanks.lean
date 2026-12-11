/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderDiagramPullback
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTensorDiagram
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCompactCohomology

/-! Both arithmetic coordinate systems in the finite-equation estimate are
defined over the integral character order. The comparison with the original
universal systems holds degree by degree on the geometric fibre. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.BettiPhaseGraph
open EtaleLinearHom EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
variable (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] (r u : A)
    (et : Algebra.Etale A (KummerSign.Cover u))
local notation "orig" => traceCoordinateTower (k := k) L r
local notation "D" => orderTraceDiagram ι ψ L r
local notation "baseScheme" => Spec (.of A)
local notation "sign" T:arg => tensorCoefficientRight (KummerSign.signSheaf u et T)

@[no_expose] def signedTraceOrderDiagramIso (odd : ringChar k ≠ 2) :
    ((orig) ⋙ sign (Λ)) ⋙ extendCoeff (baseScheme) (π) ≅ (D) ⋙ sign (O) := by
  let split := characterOrder_linearSection ι ψ odd
  let a := splitQuadraticSheafIso (π) split.choose split.choose_spec u et
  exact Functor.isoWhiskerLeft (orig) (splitTensorCoefficientIso (π) split.choose split.choose_spec _ _ a) ≪≫
    Functor.isoWhiskerRight (traceOrderDiagramIso ι ψ L r) (sign (O))

@[no_expose] def pulledSignedTraceOrderDiagramIso (odd : ringChar k ≠ 2) {V : Scheme.{0}} (w : V ⟶ (baseScheme)) :
    (((orig) ⋙ sign (Λ)) ⋙ arithmeticPullback w (ModuleCat.{0} (Λ))) ⋙ extendCoeff V (π) ≅
      ((D) ⋙ sign (O)) ⋙ arithmeticPullback w (ModuleCat.{0} (O)) :=
  Functor.isoWhiskerLeft ((orig) ⋙ sign (Λ)) (extendCoeffPullbackIso w (π)).symm ≪≫
    Functor.isoWhiskerRight (signedTraceOrderDiagramIso ι ψ L r u et odd) _

variable {V X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j] (d : ℕ)

/-- Ordinary rational compact rank of a diagram already defined over the
integral order, using its finite fraction field. -/
abbrev orderSystemRank (T : ℕᵒᵖ ⥤ ModSheaf V (O)) :=
  Module.finrank (characterCoefficientField ι ψ) ((ModuleCat.extendScalars (orderToCharacterField ι ψ)).obj
    (limit (T ⋙ fourierCompactModuleFunctor j (O) d)))

theorem compactTowerRank_of_orderSystem (T : ℕᵒᵖ ⥤ ModSheaf V (Λ)) (G : ℕᵒᵖ ⥤ ModSheaf V (O))
    (e : T ⋙ extendCoeff V (π) ≅ G) (odd : ringChar k ≠ 2) :
    compactTowerRank j T ι ψ d = orderSystemRank ι ψ j d G := by
  rw [compactTowerRank_eq_orderCompactRank j d ι ψ T odd]
  let h := Functor.isoWhiskerRight e (fourierCompactModuleFunctor j (O) d)
  exact ((ModuleCat.extendScalars (orderToCharacterField ι ψ)).mapIso (lim.mapIso h)).toLinearEquiv.finrank_eq

end DimensionGrowth.BettiPhaseGraph
