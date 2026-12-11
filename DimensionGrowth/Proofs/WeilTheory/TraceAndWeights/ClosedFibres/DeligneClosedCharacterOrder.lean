/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCharacterTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiDerivedCoordinateRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCoordinateRanks

/-! Closed phase fibres on the original additive and Kummer covers,
computed with the finite quotients of the order of the specified
character and Stacks' absolute derived compact cohomology. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Deligne
open EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
section Chart
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] (r : R)
    {F : Type} [Field F] {f : Spec (.of R) ⟶ Spec (.of F)} (C : TauCeti.Compactification f) (i : ℕ)
local notation "T" => fourierIntegralLevelDiagram (k := k) r
local notation "D" => orderTraceDiagram ι ψ k r
local notation "change" => extendCoeff (Spec (.of R)) (characterOrderMap ι ψ).toRingHom

/-- Over the same base field the regular-character diagram extends to
the actual character-order diagram, with its successive quotient maps. -/
@[no_expose] def geometricOrderCharacterTower : (T) ⋙ (change) ≅ (D) :=
  Functor.isoWhiskerRight (traceCoordinateTowerIso (k := k) k r odd).symm (change) ≪≫
    traceOrderDiagramIso ι ψ k r

include odd in
theorem compactAdditiveRank_eq_derivedOrder :
    compactTowerRank C.j (T) ι ψ i = derivedOrderSystemRank ι ψ C i (D) :=
  (compactTowerRank_of_orderSystem ι ψ C.j i (T) (D) (geometricOrderCharacterTower ι ψ odd r) odd).trans
    (orderSystemRank_eq_derived ι ψ C i (D))

variable (u : R) (et : Algebra.Etale R (KummerSign.Cover u))
local notation "twist" Λ:arg => tensorCoefficientRight (KummerSign.signSheaf u et Λ)

/-- The same extension takes the integral quadratic sign to the sign
over the character order, before compact cohomology. -/
@[no_expose] def geometricOrderSignedTower :
    signedTower (k := k) r u et ⋙ (change) ≅ (D) ⋙ twist (O) :=
  Functor.isoWhiskerRight (traceSignedCoordinateTowerIso (k := k) k r u et odd).symm (change) ≪≫
    signedTraceOrderDiagramIso ι ψ k r u et odd

include odd in
theorem compactSignedRank_eq_derivedOrder :
    compactTowerRank C.j (signedTower (k := k) r u et) ι ψ i = derivedOrderSystemRank ι ψ C i ((D) ⋙ twist (O)) :=
  (compactTowerRank_of_orderSystem ι ψ C.j i _ _ (geometricOrderSignedTower ι ψ odd r u et) odd).trans
    (orderSystemRank_eq_derived ι ψ C i _)
end Chart

variable {n : ℕ} {S : Set (Vec (Alg k) n)} {v u : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
    (nz : ∀ x ∈ S, u x ≠ 0) (i : ℕ)
local notation "A" => fourierComponentRing S
local notation "B" => U.unitChart
local notation "loc" => algebraMap (A) (B)
local notation "base" T:arg => ((algebraMap (Alg k) T).comp (algebraMap k (Alg k))).toAlgebra

def closedAdditiveOrderRank : ℕ :=
  letI := phaseCoordinateRing_nontrivial M
  letI := geometricTwo_neZero odd
  letI := base (A)
  let C := (fourierAmbientCoverModel (k := k) (K := Alg k) M.phase).base
  derivedOrderSystemRank ι ψ C i (orderTraceDiagram ι ψ k M.phase)

theorem closedAdditiveModule_rank_order :
    Module.finrank Coeff (closedAdditiveModule M odd ι ψ i) = closedAdditiveOrderRank ι ψ odd M i := by
  let := phaseCoordinateRing_nontrivial M
  let := geometricTwo_neZero odd
  let := base (A)
  exact compactAdditiveRank_eq_derivedOrder ι ψ odd M.phase
    (fourierAmbientCoverModel (k := k) (K := Alg k) M.phase).base i

def closedSignedOrderRank : ℕ :=
  letI := U.unitChart_nontrivial nz
  letI := base (B)
  let C := U.unitCompactification odd
  let coefficient := KummerSign.signSheaf (loc U.phase) (U.unitChartEtale odd nz) (O)
  derivedOrderSystemRank ι ψ C i (orderTraceDiagram ι ψ k (loc M.phase) ⋙ tensorCoefficientRight coefficient)

theorem closedSignedModule_rank_order :
    Module.finrank Coeff (closedSignedModule M U nz odd ι ψ i) = closedSignedOrderRank ι ψ odd M U nz i := by
  let := U.unitChart_nontrivial nz
  let := base (B)
  exact compactSignedRank_eq_derivedOrder ι ψ odd (loc M.phase) (U.unitCompactification odd) i
    (loc U.phase) (U.unitChartEtale odd nz)

end DimensionGrowth.Deligne
