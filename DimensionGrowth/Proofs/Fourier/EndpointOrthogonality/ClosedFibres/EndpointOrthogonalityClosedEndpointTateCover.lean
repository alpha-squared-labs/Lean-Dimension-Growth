/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityIncidenceBinaryProperComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedTateResidue
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateEmbedding

/-! The original top sheaf on its given residual torsor. A root of the
phase in the parameter algebra gives the global residue-linear two-shift. -/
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

/-- For any finite binary coefficient ring, the actual top sheaf on its
original residual torsor is the original residual line as an additive
sheaf. This holds for the regular group rings as well. -/
@[no_expose] def closedIncidenceOriginal_topResidualCover {Λ : Type} [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (a : ℕ) (ann : ∀ y : Λ, (2^a) • y = 0)
    (proper : E.closedIncidenceBinaryProperComparison h l D 2 := E.closedIncidenceBinaryProperComparison_proved h l D 2) :
    underlyingAbelian ((arithmeticPullback (P).hom (ModuleCat.{0} Λ)).obj (Tate ψ)) ≅
    underlyingAbelian ((arithmeticPullback (P).hom (ModuleCat.{0} Λ)).obj (G ψ)) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : LocallyOfFiniteType (g) := chartParameter_locallyOfFiniteType (Z)
  let M := ModuleCat.{0} Λ
  let N := ModuleCat.of Λ Λ
  let pull := arithmeticPullback (P).hom M
  let U := sheafCompose (P).left.smallEtaleTopology (forget₂ M Ab)
  let e := pull.mapIso (E.closedIncidenceOriginal_projectiveHigher h l D ψ 1) ≪≫
    residualCover_ordinaryHigher (f := (W).p) (r) (finiteEtale_fibre k _ (r)).1 ψ 2
  let trace := projectiveTateConstant_underlyingOfBinary (Alg k) (g)
    (binaryProper_topBound (Alg k) (R) proper) N a ann
  let cmp := arithmeticPullbackForget («R» := Λ) (P).hom
  exact U.mapIso e ≪≫ (cmp.app _).symm ≪≫ (arithmeticPullback (P).hom Ab).mapIso trace ≪≫
    cmp.app _ ≪≫ U.mapIso (arithmeticPullbackConstant M (P).hom N ≪≫
      (residualCover_pullbackConstant (r) (finiteEtale_fibre k _ (r)).1 ψ).symm)

local notation "L" a:arg => ZMod (2^a)
local notation "F" a:arg χ:arg => E.freeChartCharacter h l (Z) (L a) χ

private theorem residueAnnihilator (a : ℕ) (y : L a) : (2^a) • y = 0 := by
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

/-- The original character, with its module structure, computes the top
direct image on the residual torsor for all cyclic precisions. -/
@[no_expose] def closedIncidenceOriginal_residueTopCover (a : ℕ) (ψ : AddChar k (L a))
    (proper : E.closedIncidenceBinaryProperComparison h l D 2 := E.closedIncidenceBinaryProperComparison_proved h l D 2) :
    (arithmeticPullback (P).hom (ModuleCat.{0} (L a))).obj (Tate ψ) ≅
    (arithmeticPullback (P).hom (ModuleCat.{0} (L a))).obj (G ψ) :=
  residueModuleSheafIsoOfAdditive _ (E.closedIncidenceOriginal_topResidualCover h l D ψ a
    (residueAnnihilator a) proper)

open ArtinSchreierTwist.FiniteCoefficients
local notation "χ" a:arg => universal k (ZMod (2^a))
local notation "MP" a:arg => arithmeticPullback (P).hom (ModuleCat.{0} (Level k a))

/-- The top additive sheaf at the true regular binary precision uses the
same residual cover and the same mod-two comparison for every precision. -/
@[no_expose] def closedIncidenceOriginal_regularTopCover (a : ℕ)
    (proper : E.closedIncidenceBinaryProperComparison h l D 2 := E.closedIncidenceBinaryProperComparison_proved h l D 2) :
    underlyingAbelian ((MP a).obj (Tate (χ a))) ≅ underlyingAbelian ((MP a).obj (G (χ a))) := by
  have : Finite (Level k a) := finite_level k a
  apply E.closedIncidenceOriginal_topResidualCover h l D (χ a) a _ proper
  intro y
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2^a)), ZMod.natCast_self, zero_smul]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- At cyclic binary precision an actual Artin–Schreier root in the
parameter algebra gives the complete global Tate shift on the given
incidence chart. -/
@[no_expose] def closedIncidenceOriginal_splitResidueShift (a : ℕ) (ψ : AddChar k (L a))
    (x : R) (root : x ^ Fintype.card k - x = r)
    (proper : ∀ d : ℕ, E.closedIncidenceBinaryProperComparison h l D (d+1) :=
      fun d ↦ E.closedIncidenceBinaryProperComparison_proved h l D (d+1)) :
    (chartCompactImage (V) (L a)).obj (F a ψ) ≅ (DerivedCategory.Plus.singleFunctor
      (Sheaf (B).smallEtaleTopology (ModuleCat.{0} (L a))) 2).obj (G ψ) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : LocallyOfFiniteType (g) := chartParameter_locallyOfFiniteType (Z)
  let N := ModuleCat.of (L a) (L a)
  let ann := residueAnnihilator a
  let τ := residualCharacter_rootConstant (r) (finiteEtale_fibre k _ (r)).1 ψ x root
  let P₂ := binaryProper_topBound (Alg k) (R) (proper 1)
  let c := projectiveTateConstant_underlyingOfBinary (Alg k) (g) P₂ N a ann
  let top := (H (L a)).mapIso ((arithmeticPullback (W).p _).mapIso τ ≪≫
    arithmeticPullbackConstant _ (W).p N) ≪≫ residueModuleSheafIsoOfAdditive _ c ≪≫ τ.symm
  exact E.closedIncidenceOriginal_concentratedOfBinary h l D ψ a ann
    (fun d hd ↦ binaryProper_offBound (Alg k) (R) d hd (proper d)) ≪≫
    (DerivedCategory.Plus.singleFunctor _ 2).mapIso
      (E.closedIncidenceOriginal_projectiveHigher h l D ψ 1 ≪≫ top)

end DimensionGrowth.Endpoint
