/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientAffineCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticSectionFlag
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticCurveSum
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientSectionAmplitude

/-! The compact groups on the unsigned multiplier chart compute the top
arithmetic row of a section flag, over the original coefficient field. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "B" => parameterSite
local instance (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] [IsAlgClosure L (Alg k)] {m n : ℕ}
local notation "Ω" => Alg k
local notation "chart" => multiplierChartAlgebra (L:=L) (1 : Poly Ω m)
local notation "Aₙ" => ↥(multiplierRing (chart) n)
local notation "loc" => algebraMap (Poly Ω m) (Localization.Away (1 : Poly Ω m))
local notation "idx" => (Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) (1 : Poly Ω m))
local notation "O" => ↥(characterOrder ι ψ)
local notation "up" => sheafCompose (Spec (.of (Aₙ))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "value" P:arg => multiplierAmbientEvaluation (chart) (loc) (map (algebraMap L Ω) P)
local notation "T" P:arg => orderTraceDiagram ι ψ L (value P) ⋙ (up)
local notation "x" => parameterBasepoint L (MvPolynomial.eval (fun _ : Fin (m+n) ↦ (0:L)))
local notation "j" => affineCompactification L (m+n)

local instance : Nontrivial (Aₙ) :=
  (ambientAffineCoordinates L Ω m n).symm.toEquiv.nontrivial

theorem ambientAffine_topRanks (odd : ringChar k ≠ 2) (P : MvPolynomial (Fin n ⊕ Fin m) L) :
    ∃ J : CompactificationOf (Over.mk ((pr) ≫ (g))), ∀ q : ℕ,
      multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) J q (T P) =
        sectionPhaseRank ι ψ (rename (idx) P) q := by
  let e := ambientAffineCoordinates L Ω m n
  have : IsNoetherianRing (Aₙ) := isNoetherianRing_of_ringEquiv (Poly Ω (m+n)) e.toRingEquiv
  have : IsNormal (Spec (.of (Poly L (m+n)))) := isNormal_spec_of_isIntegrallyClosed _
  let Q := rename (idx) P
  let φ := ambientAffineChange L Ω m n
  have eq : φ Q = value P := ambientAffineCoordinates_phase L Ω m n P
  obtain ⟨J,all⟩ := orderPhase_geometricRank_onChart (L:=L) ι ψ Q (x) (B)
    (schemeSizeBelow_spec_mvPolynomial L (B) (Fin (m+n))) (j) φ ((pr) ≫ (g))
    (ambientAffineChange_cartesian L Ω m n) odd
  refine ⟨J,fun q ↦ ?_⟩
  have h := all q
  rw [eq] at h
  unfold sectionPhaseRank affineCharacterCompactRank
  exact h

/-- On the original unsigned one-dimensional multiplier chart the full rank
sum is bounded without a hyperplane restriction. -/
theorem ambientAffine_curveSum (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (D : ℕ) (large : D*2 < ringChar k) :
    AmbientAdditiveChartBound ι ψ L (m:=1) (n:=0) 1 D (4*D+4) := by
  intro _ P deg
  let idx₁ := (Equiv.sumComm (Fin 0) (Fin 1)).trans finSumFinEquiv
  let Q : Poly L 1 := rename idx₁ P
  let x₁ := parameterBasepoint L (MvPolynomial.eval (fun _ : Fin 1 ↦ (0:L)))
  let j₁ := affineCompactification L 1
  obtain ⟨J,cmp⟩ := ambientAffine_topRanks ι ψ L odd P
  refine ⟨J,fun ds ↦ ?_⟩
  have c := Algebra.ringChar_eq k L
  have h := affineCharacterCompactRank_curveSum ι ψ (B) x₁ j₁ nt (c ▸ odd) Q D (c ▸ large)
    ((totalDegree_rename_le idx₁ P).trans deg) ds
  apply le_trans (Finset.sum_le_sum _) (h.trans (by omega))
  intro i _
  by_cases neg : i < 0
  · exact (ambientSectionRank_outside ι ψ L 1 odd _ J i (Or.inl neg)).1.le.trans (Nat.zero_le _)
  · have nat := Int.toNat_of_nonneg (by omega : 0 ≤ i)
    have same := (cmp i.toNat).le
    unfold sectionPhaseRank at same
    rw [nat] at same
    exact same

end DimensionGrowth.BettiPhaseGraph
