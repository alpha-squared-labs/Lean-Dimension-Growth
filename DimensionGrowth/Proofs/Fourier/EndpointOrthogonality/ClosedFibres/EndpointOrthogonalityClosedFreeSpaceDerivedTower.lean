/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceSheafTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactDiagramConcentration

/-! The relative compact image of the original phase diagram on the
geometric closed incidence chart, with all coefficient transitions. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "P" => MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l)
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "C" => freeSpaceLineModel (Alg k) (R) f
local notation "Λ" => Integral k
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

/-- Over the entire closed chart the original integral compact diagram is
the residual integral character diagram concentrated in degree twice the
free rank. The natural isomorphism uses the prescribed reduction maps. -/
@[no_expose] def closedIncidence_derivedSheafTower :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    fourierIntegralLevelDiagram (k := k) (P) ⋙ chartCompactImage (C) (Λ) ≅
      fourierIntegralLevelDiagram (k := k) (r) ⋙
        DerivedCategory.Plus.singleFunctor (ModSheaf (B) (Λ)) (2*f : ℕ) := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact compactDiagram_single (C) (Λ) _ (2*f) _ (E.closedIncidence_topSheafTower h l D)
    (E.closedIncidence_integralDiagram_off h l D)

end DimensionGrowth.Endpoint
