/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkSlopeMass
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiPureSectionBounds

/-! The numerical passage from the Fredholm zero and pole slope counts
to the pure toric degree estimate, Adolphson–Sperber (5.3), (5.6),
(5.15)–(5.16). No choice of denominator changes the degree difference. -/
@[expose] public noncomputable section
open Finset Filter Polynomial
open scoped Topology Classical
namespace DimensionGrowth.BettiPhaseGraph

def dworkSlopeDifference {r t : ℕ} (d : ℕ) (a : Fin r → ℝ) (b : Fin t → ℝ) (x : ℝ) : ℝ :=
  ∑ i,dworkSimplexMass d (x-a i) - ∑ j,dworkSimplexMass d (x-b j)

private theorem sumLimit {r : ℕ} (d : ℕ) (a : Fin r → ℝ) :
    Tendsto (fun n : ℕ ↦ (d+1).factorial*(∑ i,dworkSimplexMass d (n-a i))/(n:ℝ)^(d+1)) atTop (𝓝 (r:ℝ)) := by
  simp_rw [mul_sum,Finset.sum_div]
  simpa using (tendsto_finsetSum univ (fun i _ ↦ dworkSimplexMass_limit d 1 (a i) one_pos))

/-- A nonnegative integrated Fredholm count with lattice bound of degree
D gives an oriented rational degree between zero and D^d. An arbitrary
fixed displacement of the majorant is harmless. -/
theorem dworkDegree_le_of_slopeComparison {r t : ℕ} (d D : ℕ) (pos : 0<D)
    (a : Fin r → ℝ) (b : Fin t → ℝ) (c : ℝ)
    (slope : ∀ᶠ n : ℕ in atTop, 0≤dworkSlopeDifference d a b n ∧
      dworkSlopeDifference d a b n≤dworkSimplexMass d (D*(n:ℝ)-c)/D) :
    t≤r ∧ r≤t+D^d := by
  let C (n : ℕ) := ((d+1).factorial:ℝ)/(n:ℝ)^(d+1)
  have lim : Tendsto (fun n : ℕ ↦ C n*dworkSlopeDifference d a b n) atTop (𝓝 ((r:ℝ)-t)) := by
    convert (sumLimit d a).sub (sumLimit d b) using 1
    funext n
    dsimp [C,dworkSlopeDifference]
    ring
  have positive : (0:ℝ)<D := by exact_mod_cast pos
  have upper : Tendsto (fun n : ℕ ↦ C n*(dworkSimplexMass d (D*(n:ℝ)-c)/D)) atTop (𝓝 ((D:ℝ)^d)) := by
    convert (dworkSimplexMass_limit d D c positive).div_const (D:ℝ) using 1
    · funext n
      dsimp [C]
      ring
    · rw [pow_succ,mul_div_cancel_right₀ _ positive.ne']
  have zero : (0:ℝ)≤(r:ℝ)-t := ge_of_tendsto lim (by
    filter_upwards [slope] with n hn
    exact mul_nonneg (show 0≤C n by dsimp [C]; positivity) hn.1)
  have cap : (r:ℝ)-t≤(D:ℝ)^d := le_of_tendsto_of_tendsto lim upper (by
    filter_upwards [slope] with n hn
    exact mul_le_mul_of_nonneg_left hn.2 (show 0≤C n by dsimp [C]; positivity))
  constructor
  · exact_mod_cast (sub_nonneg.mp zero)
  · exact_mod_cast (show (r:ℝ)≤t+(D:ℝ)^d by linarith)

/-- The remaining arithmetic data are a rational factorization for the
original positive extension traces, the nonnegative integrated count of
the entire Fredholm determinant, and its upper Newton polygon comparison.
The orientation permits either parity of the torus dimension. -/
def DworkSlopeComparison (S : ℕ → ℂ) (d D : ℕ) : Prop :=
  ∃ P Q : ℂ[X], (HasRationalPhaseL S P Q ∨ HasRationalPhaseL (-S) P Q) ∧
    ∃ (a : Fin P.natDegree → ℝ) (b : Fin Q.natDegree → ℝ) (c : ℝ),
      ∀ᶠ n : ℕ in atTop, 0≤dworkSlopeDifference d a b n ∧
        dworkSlopeDifference d a b n≤dworkSimplexMass d (D*(n:ℝ)-c)/D

theorem dworkEulerDegree_of_slopeComparison {S : ℕ → ℂ} {d D : ℕ} (pos : 0<D)
    (comparison : DworkSlopeComparison S d D) : PhaseEulerDegreeBound S (D^d) := by
  obtain ⟨P,Q,rat,a,b,c,slope⟩ := comparison
  obtain ⟨lo,hi⟩ := dworkDegree_le_of_slopeComparison d D pos a b c slope
  have deg : ((P.natDegree:ℤ)-Q.natDegree).natAbs≤D^d := by
    rw [← Int.ofNat_sub lo,Int.natAbs_natCast]; omega
  rcases rat with h | h
  · exact ⟨P,Q,h,deg⟩
  · exact ⟨Q,P,by simpa using h.neg,by rw [←Int.natAbs_neg,neg_sub]; exact deg⟩

end DimensionGrowth.BettiPhaseGraph
