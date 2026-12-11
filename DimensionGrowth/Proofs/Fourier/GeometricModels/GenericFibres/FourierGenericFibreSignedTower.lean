/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFibreSupportCut
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueUnifiedSignedRank
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks

/-! Comparison of the relative cut and its integral signed coefficient with
the precise diagram computing the compact rank of a geometric phase. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
open EndpointOrthogonality Deligne BettiPhaseGraph EtaleCompactSections FourierConstructibleCurve
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {A : Type} [CommRing A] {n : ℕ}
local notation "aff" A:arg => Spec (.of (Poly A n))
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) φ))

/-- A relative tree agreeing with the canonical geometric tree gives the
actual selector as a natural comparison on every chart above the fibre. -/
def genericFibreChartSelectorIso {K : Type} [Field K] [IsAlgClosed K] (φ : A →+* K)
    (S : Set (Vec K n)) (T : OpenClosedCut (aff A))
    (eq : T.pull (sp φ) = canonicalSupportCut K S (n+1))
    {X Y : Scheme.{0}} (a : X ⟶ aff A) (π : Y ⟶ Spec (.of (fourierComponentRing S))) (f : Y ⟶ X)
    (square : f ≫ a = supportChartMap S π ≫ (sp φ)) (R : Type) [CommRing R] :
    (T.pull a).selector R ⋙ arithmeticPullback f (ModuleCat.{0} R) ≅
      arithmeticPullback f (ModuleCat.{0} R) ⋙ chartSelector S π R := by
  have chart : (T.pull a).pull f = chartSupportCut S π := by
    rw [OpenClosedCut.pull_comp, square, ← OpenClosedCut.pull_comp, eq]
    rfl
  exact (T.pull a).selectorBaseChange f R ≪≫ Functor.isoWhiskerLeft _
    (eqToIso (congrArg (fun tree ↦ tree.selector R) chart))

variable {k : Type} [Field k] [Fintype k] {p : ℕ} (E : Phase k p n) (z : Vec (Alg k) p)
local notation "Ω" => Alg k
local notation "dom₀" => E.domain z
local notation "Q" => fourierComponentRing (dom₀)
local notation "Λ" => ArtinSchreierTwist.FiniteCoefficients.Integral k
variable (P : ConstructiblePhaseModel (k := k) (E.domain z) (E.value z))
    (U : ConstructiblePhaseModel (k := k) (E.domain z) (E.unit z))
local notation "B" => U.unitChart
local notation "v" => algebraMap (Q) (B)
local notation "π" => Spec.algebraMap (Q) (B)
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] (r u : R)
    (et : Algebra.Etale R (KummerSign.Cover u))
    (φ : A →+* Alg k) (T : OpenClosedCut (Spec (.of (Poly A n))))
    (a : Spec (.of R) ⟶ Spec (.of (Poly A n))) (f : R →+* U.unitChart)
local notation "f₀" => Spec.map (CommRingCat.ofHom f)
local notation "gnd" => ((algebraMap (Alg k) (B)).comp (algebraMap k (Alg k))).toAlgebra
local notation "D" => signedTower (k := k) r u et
local notation "L" => (T.pull a).selector (Λ)
local notation "pb" => arithmeticPullback (f₀) (ModuleCat.{0} (Λ))

variable (cut : T.pull (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) φ))) =
      canonicalSupportCut (Alg k) (E.domain z) (n+1))
    (square : Spec.map (CommRingCat.ofHom f) ≫ a = supportChartMap (E.domain z) (Spec.algebraMap (fourierComponentRing (E.domain z)) U.unitChart) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) φ)))
    (base : ∀ c : k, f (algebraMap k R c) = algebraMap (Alg k) U.unitChart (algebraMap k (Alg k) c))
    (phase : f r = algebraMap (fourierComponentRing (E.domain z)) U.unitChart P.phase)
    (weight : f u = algebraMap (fourierComponentRing (E.domain z)) U.unitChart U.phase)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ E.domain z, E.unit z x ≠ 0)

include cut square base phase weight in
/-- The relative selected coefficient pulls back to the original signed
tower by one diagram isomorphism intertwining all transitions. -/
def genericFibreSignedTowerIso {b : ℕ} (cx : complexity (dom₀) b) :
    let := U.unitChart_nontrivial nz
    let := gnd
    (D) ⋙ (L) ⋙ (pb) ≅ signedTower (k := k) ((v) P.phase) ((v) U.phase) (U.unitChartEtale odd nz) ⋙ U.unitChartCut := by
  let := U.unitChart_nontrivial nz
  let := gnd
  let : Algebra.FiniteType Ω (B) := Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  let : IsNoetherian (Spec (.of (B))) := finiteTypeSpecNoetherian Ω (B)
  have selector := genericFibreChartSelectorIso φ (dom₀) T cut a (π) (f₀) square (Λ)
  exact cutCoefficientTowerIso (signedTower_baseChange (k := k) f base r u _ _ phase weight et (U.unitChartEtale odd nz))
    (by simpa only [ConstructiblePhaseModel.unitChartCut, U.phaseChartSelector_eq _ cx] using selector)

include cut square base phase weight odd nz in
/-- On every nonempty original polynomial phase the compact groups of
the specialized relative diagram compute the shared rank, also for a
constant quadratic unit, in all degrees and for any compactification. -/
theorem genericFibreSignedCompactRank {b : ℕ} (cx : complexity (dom₀) b)
    (C : TauCeti.Compactification (Spec.algebraMap Ω (B))) (seed : EtaleData)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Module.finrank Coeff ((ModuleCat.extendScalars (ArtinSchreierTwist.FiniteCoefficients.specialize k ι ψ)).obj
      (limit (((D) ⋙ (L) ⋙ (pb)) ⋙ fourierCompactModuleFunctor C.j (Λ) i))) =
      (seed.withGeometricRanks ι).rank E ψ z i := by
  let := U.unitChart_nontrivial nz
  let := gnd
  let co := genericFibreSignedTowerIso (φ := φ) E z P U r u et T a f cut square base phase weight odd nz cx
  let cmp := (ModuleCat.extendScalars (ArtinSchreierTwist.FiniteCoefficients.specialize k ι ψ)).mapIso
    (HasLimit.isoOfNatIso (Functor.isoWhiskerRight co (fourierCompactModuleFunctor C.j (Λ) i)))
  have rank := (cmp ≪≫ (ConstructiblePhaseModel.signCompactOnModel (U := U) (P := P) nz odd C ι ψ i).symm).toLinearEquiv.finrank_eq
  apply rank.trans
  by_cases one : ∀ x ∈ (dom₀), E.unit z x = 1
  · exact (trivialUnitCompactIso P U cx odd nz one ι ψ i).toLinearEquiv.finrank_eq.symm.trans
      (constructibleGeometricAdditiveRank E z seed ι ψ P ⟨b,cx⟩ odd one i).symm
  · exact (geometricRanks_kummer seed ι E ψ z i P U nz odd one).symm

end DimensionGrowth.Fourier
