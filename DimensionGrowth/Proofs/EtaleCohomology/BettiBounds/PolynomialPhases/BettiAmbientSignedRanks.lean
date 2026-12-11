/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientSignedCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticSignedRankComparison
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseGeometricInputs
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiConstructibleCoefficients
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerPullback

/-! On the original marked multiplier chart the compact rank of the integral
tensor tower agrees, in every degree, with the signed arithmetic rank. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 5000
local notation "B" => parameterSite
local instance ambientSignedRankRightAdjoint (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance ambientSignedRankWeakSheafify (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] [IsAlgClosure L (Alg k)]
    {m n : ℕ} (j : Fin m)
local notation "Ω" => Alg k
local notation "h" => (X j : Poly Ω m)
local notation "chart" => multiplierChartAlgebra (L:=L) (h)
local notation "Aₙ" => ↥(multiplierRing (chart) n)
local notation "l" => algebraMap (Poly Ω m) (Localization.Away (h))
local notation "idx" => (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv
local notation "v" => (idx) (Sum.inr j)
local notation "A" => signedCoordinateRing L (v)
local notation "inc" => algebraMap (Poly L (m+n)) (A)
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) (h))
local notation "O" => ↥(characterOrder ι ψ)
local notation "up" R:arg => sheafCompose (Spec (.of R)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "value" P:arg => multiplierAmbientEvaluation (chart) (l) (map (algebraMap L Ω) P)
local notation "T" P:arg => orderTraceDiagram ι ψ L (value P) ⋙ up (Aₙ)
local notation "mark" => (inc) (X (v))
local notation "unit" => IsLocalization.Away.algebraMap_isUnit (S:=A) (X (v))
local notation "oddL" odd:arg => ((Algebra.ringChar_eq k L) ▸ odd : ringChar L ≠ 2)

local instance ambientSignedRankNontrivial : Nontrivial (Aₙ) := (ambientSignedCoordinates L Ω n j).symm.toEquiv.nontrivial

theorem ambientSigned_topRanks (odd : ringChar k ≠ 2) (P : MvPolynomial (Fin n ⊕ Fin m) L)
    (x : GeometricPoint (Spec (.of (A)))) (jc : CompactificationOf (Over.mk (Spec.algebraMap L (A)))) :
    ∃ J : CompactificationOf (Over.mk ((pr) ≫ (g))), ∀ et : Algebra.Etale (chart) (KummerSign.Cover ((l) (h))),
      let N := (up (chart)).obj (KummerSign.signSheaf ((l) (h)) et (O))
      ∀ q : ℕ, multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) J q
        ((T P) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (pr)).obj N)) =
        signedCoordinateCompactRank (v) (B) ι ψ x jc (oddL odd) (rename (idx) P) q := by
  have : IsNoetherianRing (Aₙ) := isNoetherianRing_of_ringEquiv (signedCoordinateRing Ω (v))
    (ambientSignedCoordinates L Ω n j).toRingEquiv
  have : IsIntegrallyClosed (Poly L (m+n)) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : IsIntegrallyClosed (A) := isIntegrallyClosed_of_isLocalization (A) (Submonoid.powers (X (v) : Poly L (m+n)))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (v)))
  have : IsNormal (Spec (.of (A))) := isNormal_spec_of_isIntegrallyClosed _
  have : IrreducibleSpace (PrimeSpectrum (A)) := PrimeSpectrum.irreducibleSpace
  have : ConnectedSpace (Spec (.of (A))) := IrreducibleSpace.connectedSpace (PrimeSpectrum (A))
  let φ := ambientSignedChange L Ω n j
  let u := (l) (h)
  let w := multiplierGround (chart) n u
  let two := signedCoordinate_two (v) (oddL odd)
  have wu : IsUnit w := by
    rw [← show φ (mark) = w from ambientSignedChange_mark L Ω n j]
    exact (unit).map φ
  have wt : IsUnit (2 : Aₙ) := by simpa only [map_ofNat] using two.map φ
  let ew := (KummerSign.cover_finiteEtale w wu wt).1
  obtain ⟨J,all⟩ := signedPhase_geometricRank_onChart (L:=L) ι ψ ((inc) (rename (idx) P))
    (mark) (unit) two x (B) (signedCoordinate_small (v) (B)) jc φ ((pr) ≫ (g)) (value P) w
    (ambientSignedChange_phase L Ω n j P) (ambientSignedChange_mark L Ω n j) ew
    (ambientSignedChange_cartesian L Ω n j) odd
  refine ⟨J,fun et ↦ ?_⟩
  let : Algebra (chart) (Aₙ) := (multiplierGround (chart) n).toRingHom.toAlgebra
  let N := KummerSign.signSheaf u et (O)
  let a := (liftedModuleInverseImage (O) (pr)).app N ≪≫
    (up (Aₙ)).mapIso (KummerSign.signSheaf_baseChange u w rfl et ew (O))
  intro Nlift q
  let e := Functor.isoWhiskerLeft (T P) ((curriedTensor _).flip.mapIso a)
  exact (multiplierCompactOrderRank_congr ι ψ _ _ J J q q _ _
    (Functor.isoWhiskerRight e (multiplierCompactDegree (O) _ J q))).trans (all q)

end DimensionGrowth.BettiPhaseGraph
