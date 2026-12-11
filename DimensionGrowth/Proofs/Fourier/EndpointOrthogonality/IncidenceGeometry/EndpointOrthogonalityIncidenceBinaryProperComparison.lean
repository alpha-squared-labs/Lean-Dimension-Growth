/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveLineBinaryComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointBinaryPrecision
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperComparisonUnderlying
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityBinaryProperBounds
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactTateProperIso

/-! The degreewise binary comparison on the compactified affine line in
`Claim.nonsplitOrthogonality`. Both sides are computed over the actual parameter scheme. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (S : Type) [CommRing S] [Algebra K S]
local notation "T" => standardLineProjectiveCompactification K
local notation "W" => standardLineBaseCompactification K S (T)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "a" => pullback.fst (T).p (g)
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "N" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "Ab" => AddCommGrpCat.{0}
local notation "A" => AddCommGrpCat.of (ZMod 2)
local notation "B" R:arg => Spec (.of R)
local notation "C" R:arg => (constantSheaf (B (Polynomial R)).smallEtaleTopology M).obj (N)
local notation "E" => (extensionByZero (T).j (ZMod 2)).obj (C K)
local notation "U" R:arg => sheafCompose (B R).smallEtaleTopology (forget₂ M Ab)
/-- The existence form of the compact proper comparison in every degree for
the binary line coefficient over a locally finite type affine parameter.
The top comparison uses the global Tate class. -/
theorem compactBinaryLine_properComparison [LocallyOfFiniteType (Spec.algebraMap K S)] (d : ℕ) :
    binaryCompactProperComparison K S d := by
  let u := arithmeticPullback (g) Ab
  let H := (push (W).p (ZMod 2)).rightDerived d
  refine ⟨moduleHigherUnderlyingComparisonEquiv (T).p (g) (a) (W).p (E) d ?_⟩
  refine ?_ ≪≫ (U S).mapIso (H.mapIso (compactModelCoefficients K S (N)).symm)
  have ann (x : A) : (2^1 : ℕ) • x = 0 := by
    rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  by_cases top : d = 2
  · subst d
    let v := projectiveTate_parameterMap K (g) (A) (2^1)
      (by simp [NeZero.ne (2 : K)]) ann
    have : IsIso v := projectiveTate_isIsoOfBinaryBound K (g)
      (projectiveLine_binaryTopBound K (g)) (A) 1 ann
    exact u.mapIso (compactGeometricTopAbelian K 2 (by simpa using (NeZero.ne (2 : K))) (RingHom.id _) (N)) ≪≫
      arithmeticPullbackConstant Ab (g) (A) ≪≫ asIso v ≪≫ (positiveBinaryProjective K S 1).symm
  · have src := u.map_isZero ((U K).map_isZero (closedLineConstant_higher_off K (ZMod 2) (N) d top))
    apply src.iso
    cases d with
    | zero =>
      exact (U S).map_isZero (affineLine_relativeCompactDegreeZero S (W) (C S)
        (P := fun _ ↦ True) (Sheaf.isLocallyConstantIn_constantSheaf trivial))
    | succ j =>
      exact (binaryHigher_off (W).p (j+1) (projectiveLine_binaryOffBound K (g) j top) (A) 1 ann).of_iso
        (positiveBinaryProjective K S j)

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality
attribute [local instance] chartCoefficientAlgebra
variable {k : Type} [Field k] [NeZero (2 : Alg k)] {n t : ℕ}
    (E : Endpoint k n 1 t) (h l : Vec k n) (D : Chart (Alg k) (t+2))

/-- The original closed incidence chart satisfies all the scalar comparisons
used in its regular-precision and residual-torsor formulas. -/
theorem closedIncidenceBinaryProperComparison_proved (d : ℕ) :
    E.closedIncidenceBinaryProperComparison h l D d := by
  let Z := incidenceChart D (E.freeCoefficientPolynomial h l)
  let : Algebra (Alg k) (chartRing Z) := E.closedIncidenceAlgebra h l D
  have : LocallyOfFiniteType (Spec.algebraMap (Alg k) (chartRing Z)) := chartParameter_locallyOfFiniteType Z
  exact compactBinaryLine_properComparison (Alg k) (chartRing Z) d

end DimensionGrowth.Endpoint
