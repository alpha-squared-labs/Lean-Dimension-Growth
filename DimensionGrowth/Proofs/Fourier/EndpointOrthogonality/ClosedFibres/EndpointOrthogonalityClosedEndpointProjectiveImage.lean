/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveLineRelativeBoundary
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointOriginal
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityFreeSpaceDegreeZero
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedResidualCover
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointOriginal

/-! On the actual original incidence chart, localization computes the
closed single-coordinate contribution in all positive degrees by ordinary
projective higher direct image of the residual character. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard single_iso
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k Λ : Type} [Field k] [Fintype k] [CommRing Λ] {n t : ℕ} (E : Endpoint k n 1 t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "π" => standardCompactLineProjection (R)
local notation "e" => (MvPolynomial.uniqueAlgEquiv (R) (Fin 1)).symm
local notation "s" => Spec.map (CommRingCat.ofHom (e).toRingHom)
variable [alg : Algebra (Alg k) (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))]
  [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] (ψ : AddChar k Λ)
local notation "W" => standardLineBaseCompactification (Alg k) (R) (standardLineProjectiveCompactification (Alg k))
local notation "V" => E.closedIncidenceCompactification h l D
local notation "M" => ModuleCat.{0} Λ
local notation "pb" f:arg => arithmeticPullback f M
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "G" => characterSheaf (r) (finiteEtale_fibre k _ (r)).1 ψ
local notation "F" => E.freeChartCharacter h l (Z) Λ ψ

/-- Projective higher image on the original incidence parameter, for arbitrary
coefficient rings, residual phases, and dimensions of the parameter algebra. -/
@[no_expose] def closedIncidenceOriginal_projectiveHigher (d : ℕ) :
    (chartCompactHigherImage (V) Λ (d+1)).obj (F) ≅
      ((push (W).p Λ).rightDerived (d+1)).obj ((pb (W).p).obj (G)) := by
  let w := single_over E h l D
  let c := ((arithmeticPullbackComp M (s) (π)).app (G)).symm ≪≫
    eqToIso (congrArg (fun u ↦ (pb u).obj (G)) w) ≪≫ E.incidenceChart_characterPullback h l D ψ
  let ext := compactInteriorIso (W) (s) w Λ ((pb (π)).obj (G)) ≪≫ (extensionByZero (V).j Λ).mapIso c
  exact ((push (W).p Λ).rightDerived (d+1)).mapIso ext.symm ≪≫
    standardLineRelative_compactEqProjective_pos (Alg k) (R) (G) d

local notation "C" => (constantSheaf (W).Xbar.smallEtaleTopology M).obj (ModuleCat.of Λ Λ)

/-- On the original chart in all positive degrees, the vanishing question
reduces to ordinary projective higher direct images with constant coefficients. -/
theorem closedIncidenceOriginal_positive_zero_iff (d : ℕ) :
    IsZero ((chartCompactHigherImage (V) Λ (d+1)).obj (F)) ↔
      IsZero (((push (W).p Λ).rightDerived (d+1)).obj (C)) :=
  (Iso.isZero_iff (E.closedIncidenceOriginal_projectiveHigher h l D ψ d)).trans
    (residualCover_ordinaryHigher_zero_iff (f := (W).p) (r) (finiteEtale_fibre k _ (r)).1 ψ (d+1))

/-- To recover the full original two-shift on any incidence parameter it
suffices to compute the positive ordinary cohomology of its relative projective
line with constant coefficients away from degree two and the residual line in
degree two. Compact degree zero already vanishes on this same chart. -/
@[no_expose] def closedIncidenceOriginal_shiftOfProjective
    (top : ((push (W).p Λ).rightDerived 2).obj ((pb (W).p).obj (G)) ≅ (G))
    (off : ∀ d : ℕ, d+1 ≠ 2 → IsZero (((push (W).p Λ).rightDerived (d+1)).obj (C))) :
    (chartCompactImage (V) Λ).obj (F) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (Spec (.of (R))).smallEtaleTopology M) 2).obj (G) := by
  apply boundedRightDerived_single (push (W).p Λ) _ 2 (E.closedIncidenceOriginal_projectiveHigher h l D ψ 1 ≪≫ top)
  intro n hn
  cases n with
  | zero => exact E.freeChart_relativeDegreeZero h l (Z) ψ (V)
  | succ d => exact (E.closedIncidenceOriginal_positive_zero_iff h l D ψ d).mpr (off d hn)

end DimensionGrowth.Endpoint
