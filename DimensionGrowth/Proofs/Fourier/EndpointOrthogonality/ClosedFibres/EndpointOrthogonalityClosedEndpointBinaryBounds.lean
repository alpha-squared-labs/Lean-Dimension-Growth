/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointGeometricModel
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedGeometricFiniteRing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityBinaryProperBounds
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateEmbedding

/-! On the original incidence chart of any dimension, a binary scalar
comparison in one degree controls all coefficient precisions, including the
regular character. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k Λ : Type} [Field k] [Fintype k] [CommRing Λ] {n t : ℕ} (E : Endpoint k n 1 t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "K" => Alg k
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "π" => freeChartProjection (Z) 1
local notation "V" => E.closedIncidenceCompactification h l D (alg := E.closedIncidenceAlgebra h l D)
local notation "T" k:arg => standardLineProjectiveCompactification k
local notation "W" => @standardLineBaseCompactification (K) (R) _ _ (E.closedIncidenceAlgebra h l D) (T (K))
local notation "M" => ModuleCat.{0} Λ
local notation "pb" f:arg => arithmeticPullback f M
local notation "C" Zz:arg Nn:arg => (constantSheaf (Scheme.smallEtaleTopology Zz) M).obj Nn
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap (K) (R)))
local notation "a" => pullback.fst (T (K)).p (g)
local notation "N" => ModuleCat.of Λ Λ
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] (ψ : AddChar k Λ)
local notation "F" => E.freeChartCharacter h l (Z) Λ ψ
local notation "extF" => (extensionByZero (V).j Λ).obj (F)

variable [fin : Finite Λ] [NeZero (2 : Alg k)] (a₀ : ℕ) (ann : ∀ z : Λ, (2^a₀) • z = 0)
local notation "Ab" => AddCommGrpCat.{0}
local notation "A₀" => (forget₂ M Ab).obj (N)
local notation "PC" => (constantSheaf (W).Xbar.smallEtaleTopology M).obj (N)
local notation "PCa" => (constantSheaf (W).Xbar.smallEtaleTopology Ab).obj (A₀)
local notation "Pab" d:arg => ((abelianEtalePush (W).p).rightDerived d).obj (PCa)
local notation "Pmod" d:arg => ((push (W).p Λ).rightDerived d).obj (PC)
local notation "H₀" d:arg => (chartCompactHigherImage (V) Λ d).obj (F)
local notation "res" => characterSheaf (r) (finiteEtale_fibre k _ (r)).1 ψ

include fin ann in
/-- A vanishing binary projective stalk in one positive degree forces
vanishing for the actual original sheaf throughout the entire parameter,
for any finite coefficient ring killed by a power of two. -/
theorem closedIncidenceOriginal_offOfBinary (d : ℕ) (base : binaryHigherBound (W).p (d+1) 0) :
    IsZero (H₀ (d+1)) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  apply (E.closedIncidenceOriginal_positive_zero_iff h l D ψ d).mpr
  let e := moduleHigherUnderlyingIso (W).p (PC) (d+1) ≪≫
    ((abelianEtalePush (W).p).rightDerived (d+1)).mapIso (constantUnderlyingAbelian (X := (W).Xbar) (N))
  have z := (binaryHigher_off (W).p (d+1) base (A₀) a₀ ann).of_iso e
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (sheafCompose (B).smallEtaleTopology (forget₂ M Ab)).map_injective
  exact z.eq_of_src _ _

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶
    Spec (.of (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))))
local notation "Φ" => Scheme.pointSmallEtale (S := (B)) (Ω := Ω) s

include fin ann in
/-- The one binary bound of two elements identifies the entire top stalk
at every finite precision with the underlying additive coefficient group.
The torsor used for the original residual phase is retained. -/
@[no_expose] def closedIncidenceOriginal_topOfBinary (base : binaryHigherBound (W).p 2 1) :
    (forget₂ M Ab).obj ((Φ).sheafFiber.obj (E.closedIncidenceTateSheaf h l D ψ)) ≅ A₀ := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : LocallyOfFiniteType (g) := chartParameter_locallyOfFiniteType (Z)
  let u := projectiveTate_parameterMap (K) (g) (A₀) (2^a₀) (by simp [NeZero.ne (2 : Alg k)]) ann
  have : IsIso u := projectiveTate_isIsoOfBinaryBound (K) (g) base (A₀) a₀ ann
  let τ := Classical.choice (residualCover_ordinaryHigher_stalk (r) (finiteEtale_fibre k _ (r)).1 ψ (W).p 2 s)
  let top := (Φ).sheafFiber.mapIso (E.closedIncidenceOriginal_projectiveHigher h l D ψ 1) ≪≫ τ
  let q := moduleHigherUnderlyingIso (W).p (PC) 2 ≪≫
    ((abelianEtalePush (W).p).rightDerived 2).mapIso (constantUnderlyingAbelian (X := (W).Xbar) (N))
  exact (forget₂ M Ab).mapIso top ≪≫ (((Φ).sheafFiberCompIso (forget₂ M Ab)).app (Pmod 2)).symm ≪≫
    (Φ).sheafFiber.mapIso (q ≪≫ (asIso u).symm) ≪≫ (Φ).sheafFiberConstantSheafIso (A₀)

include fin ann in
/-- After the binary proper comparisons, the original compact image is the
bounded sheaf in degree two, including its full module action. -/
@[no_expose] def closedIncidenceOriginal_concentratedOfBinary
    (off : ∀ d : ℕ, d+1 ≠ 2 → binaryHigherBound (W).p (d+1) 0) :
    (chartCompactImage (V) Λ).obj (F) ≅ (DerivedCategory.Plus.singleFunctor
      (Sheaf (B).smallEtaleTopology M) 2).obj (E.closedIncidenceTateSheaf h l D ψ) := by
  apply boundedRightDerived_single (push (V).p Λ) _ 2 (Iso.refl _)
  intro j hj
  cases j with
  | zero => exact E.freeChart_relativeDegreeZero h l (Z) ψ (V)
  | succ d => exact E.closedIncidenceOriginal_offOfBinary h l D ψ a₀ ann d (off d hj)

end DimensionGrowth.Endpoint
