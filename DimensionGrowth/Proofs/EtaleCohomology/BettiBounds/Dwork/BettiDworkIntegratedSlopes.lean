/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFredholmDiscs
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkRootProfiles
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkSlopeBoundary
import Mathlib.Tactic

/-! The logarithmic Gauss norm of the actual Fredholm determinant is
the integrated slope difference of every algebraic factorization of its
d-th difference. This also proves nonnegativity of that difference. -/
@[expose] public noncomputable section
open PowerSeries Filter
open scoped Classical Topology
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [Fintype J] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem dworkFredholm_integratedSlopes {q : ℕ} (large : 1<q) {G : MvPowerSeries J K} {ρ : ℝ}
    (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) {z : K} (nz : z≠0)
    {B : ℝ} (bpos : 0<B) (size : ‖z‖=Real.exp (-B)) (d : ℕ) {r t : ℕ}
    (a : Fin r → K) (b : Fin t → K) (na : ∀ i,a i≠0) (nb : ∀ i,b i≠0)
    (factors : (dworkDelta z)^[d] (PowerSeries.mk (dworkFredholmCoeff q G))*dworkRootFactors b=dworkRootFactors a) :
    dworkDiscLog z B (PowerSeries.mk (dworkFredholmCoeff q G))=
      fun n : ℤ ↦ dworkSlopeDifference d (fun i ↦ -Real.log ‖a i‖/B) (fun i ↦ -Real.log ‖b i‖/B) n := by
  let F := PowerSeries.mk (dworkFredholmCoeff q G)
  let L := dworkDiscLog z B F
  let s (i) := -Real.log ‖a i‖/B
  let t' (i) := -Real.log ‖b i‖/B
  let P (n : ℤ) := ∑ i,max ((n:ℝ)-s i) 0
  let Q (n : ℤ) := ∑ i,max ((n:ℝ)-t' i) 0
  have contract : ‖z‖≤1 := by rw [size,Real.exp_le_one_iff]; linarith
  obtain ⟨profile,_,left⟩ := dworkFredholm_gaussProfile large pos small bound contract bpos
  have one : constantCoeff F=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_mk,dworkFredholm_constant large pos small bound]
  have frac : DworkGaussQuotient z B ((dworkDelta z)^[d] F) (P-Q) :=
    ⟨_,_,P,Q,factors,dworkRootFactors_profile bpos size a na,dworkRootFactors_profile bpos size b nb,rfl⟩
  have diff := (profile.quotient.iterate nz one d).unique bpos.ne' frac
  apply dworkBackwardDifference_unique d
  · apply EventuallyEq.trans _ (dworkSlopeDifference_zero_left d s t').symm
    filter_upwards [eventually_le_atBot (0:ℤ)] with n hn
    exact left n hn
  · rw [dworkSlopeDifference_backward]
    exact diff

end DimensionGrowth.BettiPhaseGraph
