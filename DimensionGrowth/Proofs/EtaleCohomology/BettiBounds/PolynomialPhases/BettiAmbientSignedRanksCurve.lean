/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientSignedRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientSignedRanksCurveArithmetic
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientSectionAmplitude

/-! The punctured original line, with its genuine quadratic tensor tower, has
total compact rank at most four times the phase degree plus four. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.EtaleCohomology MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "B" => parameterSite
local instance ambientSignedCurveRightAdjoint (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance ambientSignedCurveWeakSheafify (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] [IsAlgClosure L (Alg k)]
    (j : Fin 1)
local notation "Ω" => Alg k
local notation "h" => (X j : Poly Ω 1)
local notation "chart" => multiplierChartAlgebra (L:=L) (h)
local notation "A₀" => ↥(multiplierRing (chart) 0)
local notation "l" => algebraMap (Poly Ω 1) (Localization.Away (h))
local notation "idx" => (Equiv.sumComm (Fin 0) (Fin 1)).trans finSumFinEquiv
local notation "v" => (idx) (Sum.inr j)
local notation "A" => signedCoordinateRing L (v)
local notation "pr" => multiplierSpec (multiplierGround (chart) 0)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) (h))
local notation "O" => ↥(characterOrder ι ψ)
local notation "up" R:arg => sheafCompose (Spec (.of R)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "value" P:arg => multiplierAmbientEvaluation (chart) (l) (map (algebraMap L Ω) P)
local notation "T" P:arg => orderTraceDiagram ι ψ L (value P) ⋙ up (A₀)
local notation "oddL" odd:arg => ((Algebra.ringChar_eq k L) ▸ odd : ringChar L ≠ 2)

local instance ambientSignedCurveNontrivial : Nontrivial (A₀) := (ambientSignedCoordinates L Ω 0 j).symm.toEquiv.nontrivial

theorem ambientSigned_curveSum (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (D : ℕ)
    (large : D*2 < ringChar k) :
    AmbientSignedChartBound ι ψ L (n:=0) (h) D (4*D+4) := by
  intro _ P deg
  let x := parameterBasepoint L ((signedCoordinatePoints (M:=L) (v) L) ⟨fun _ ↦ 1,one_ne_zero⟩).toRingHom
  have : SmoothOfRelativeDimension 1 (Spec.algebraMap L (A)) := signedCoordinate_smooth L (v)
  let jc : CompactificationOf (Over.mk (Spec.algebraMap L (A))) := IsCofiltered.nonempty.some
  obtain ⟨J,all⟩ := ambientSigned_topRanks ι ψ L j odd P x jc
  refine ⟨J,fun et ds ↦ ?_⟩
  let Q := rename (idx) P
  let r := signedCoordinateCompactRank (v) (B) ι ψ x jc (oddL odd) Q
  have e := signedCoordinateCompactRank_curveSum ι ψ (v) x jc (oddL odd) Q nt D
    ((Algebra.ringChar_eq k L) ▸ large) ((totalDegree_rename_le _ _).trans deg) ds
  let N := (up (chart)).obj (KummerSign.signSheaf ((l) (h)) et (O))
  let S := (T P) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (pr)).obj N)
  let t := multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) J
  change ∑ q ∈ ds, t q S ≤ _
  have : LocallyOfFiniteType (pr) := multiplierGroundSpec_finiteType 0 (chart)
  have : LocallyOfFiniteType (g) := multiplierChartGround_finiteType (L:=L) (h)
  apply le_trans (b:=∑ q ∈ ds, r q) _ (e.trans (by omega))
  apply Finset.sum_le_sum
  intro q _
  by_cases neg : q < 0
  · rw [show t q S = 0 from (ambientSectionRank_outside ι ψ L (h) odd (value P) J q (Or.inl neg)).2 (KummerSign.signSheaf ((l) (h)) et (O))]
    exact Nat.zero_le _
  · rw [← show (q.toNat : ℤ) = q by omega]
    exact (all et q.toNat).le

end DimensionGrowth.BettiPhaseGraph
