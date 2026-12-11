/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityIncidenceBinaryProperComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateCover
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterModuleLine
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateEmbedding

/-! The original top sheaf with the full regular action on its residual torsor.
A root of the residual phase gives the global regular-module two-shift. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n t : ℕ} (E : Endpoint k n 1 t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "V" => E.closedIncidenceCompactification h l D (alg := E.closedIncidenceAlgebra h l D)
local notation "W" => @standardLineBaseCompactification (Alg k) (R) _ _ (E.closedIncidenceAlgebra h l D)
  (standardLineProjectiveCompactification (Alg k))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap (Alg k) (R)))
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "P" => siteObject k (r) (finiteEtale_fibre k _ (r)).1
local notation "G" χ:arg => characterSheaf (r) (finiteEtale_fibre k _ (r)).1 χ
local notation "Tate" χ:arg => E.closedIncidenceTateSheaf h l D χ
local notation "C" X:arg N:arg => (constantSheaf (Scheme.smallEtaleTopology X) _).obj N
local notation "H" A:arg => (push (W).p A).rightDerived 2
local notation "Ab" => AddCommGrpCat.{0}
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

open ArtinSchreierTwist.FiniteCoefficients
local notation "L" a:arg => Level k a
local notation "χ" a:arg => universal k (ZMod (2^a))
local notation "M" a:arg => ModuleCat.{0} (L a)
local notation "MP" a:arg => arithmeticPullback (P).hom (M a)

/-- On the actual residual torsor, the closed single-coordinate top sheaf
is isomorphic to the original character as a regular group-ring module. -/
@[no_expose] def closedIncidenceOriginal_regularModuleTopCover (a : ℕ) :
    (MP a).obj (Tate (χ a)) ≅ (MP a).obj (G (χ a)) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : LocallyOfFiniteType (g) := chartParameter_locallyOfFiniteType (Z)
  let c := projectiveParameterRegularModuleIso (Alg k) (g) k a
  let N := ModuleCat.of (L a) (L a)
  exact (MP a).mapIso (E.closedIncidenceOriginal_projectiveHigher h l D (χ a) 1) ≪≫
    residualCover_ordinaryHigher (f := (W).p) (r) (finiteEtale_fibre k _ (r)).1 (χ a) 2 ≪≫
    (MP a).mapIso c.symm ≪≫ arithmeticPullbackConstant (M a) (P).hom N ≪≫
    (residualCover_pullbackConstant (r) (finiteEtale_fibre k _ (r)).1 (χ a)).symm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- With a root of the residual phase in the given parameter algebra, the
entire original compact image is its character, in degree two, over the
regular group ring at the stated binary precision. -/
@[no_expose] def closedIncidenceOriginal_splitRegularModuleShift (a : ℕ) (x : R)
    (root : x ^ Fintype.card k - x = r) :
    (chartCompactImage (V) (L a)).obj (E.freeChartCharacter h l (Z) (L a) (χ a)) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B).smallEtaleTopology (M a)) 2).obj (G (χ a)) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : LocallyOfFiniteType (g) := chartParameter_locallyOfFiniteType (Z)
  let N := ModuleCat.of (L a) (L a)
  let τ := residualCharacter_rootConstant (r) (finiteEtale_fibre k _ (r)).1 (χ a) x root
  let c := projectiveParameterRegularModuleIso (Alg k) (g) k a
  let top := (H (L a)).mapIso ((arithmeticPullback (W).p _).mapIso τ ≪≫
    arithmeticPullbackConstant _ (W).p N) ≪≫ c.symm ≪≫ τ.symm
  exact E.closedIncidenceOriginal_regularConcentration h l D a
    (fun d _ ↦ E.closedIncidenceBinaryProperComparison_proved h l D (d+1)) ≪≫
    (DerivedCategory.Plus.singleFunctor _ 2).mapIso (E.closedIncidenceOriginal_projectiveHigher h l D (χ a) 1 ≪≫ top)

end DimensionGrowth.Endpoint
