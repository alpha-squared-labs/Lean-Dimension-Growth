/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTorusOrthogonality
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic

/-! Summability at the closed unit polydisc and coefficient extraction
by summing over the actual Teichmüller torus. -/
@[expose] public noncomputable section
open Filter Finset MvPowerSeries IsUltrametricDist
open scoped Topology Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem dworkSummable_of_weight {A K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (w : A → ℕ) (finite : ∀ n,{a | w a<n}.Finite) {ρ : ℝ} (pos : 0≤ρ) (small : ρ<1)
    (f : A → K) (bound : ∀ a,‖f a‖≤ρ^(w a)) : Summable f := by
  classical
  apply summable_iff_vanishing_norm.mpr
  intro ε εpos
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one pos small).eventually
    (gt_mem_nhds εpos) |>.exists
  refine ⟨(finite n).toFinset,?_⟩
  intro s disj
  apply lt_of_le_of_lt _ hn
  apply norm_sum_le_of_forall_le_of_nonneg (pow_nonneg pos n)
  intro a ha
  have outside := Finset.disjoint_left.mp disj ha
  have le : n≤w a := by simpa using outside
  exact (bound a).trans (pow_le_pow_of_le_one pos small.le le)

theorem dworkWeight_finite {J : Type} [Fintype J] (n : ℕ) : {a : J →₀ ℕ | dworkWeight a<n}.Finite := by
  have eq (a : J →₀ ℕ) : Finsupp.weight (fun _ : J ↦ (1:ℕ)) a=dworkWeight a := by
    simp [Finsupp.weight_apply,Finsupp.sum_fintype,dworkWeight]
  simpa only [eq] using Finsupp.finite_of_nat_weight_lt (fun _ : J ↦ (1:ℕ)) (by simp) n

variable {F J : Type} [Field F] [Fintype F] [Fintype J] (p : ℕ) [Fact p.Prime] [CharP F p]
variable (j : F →+* dworkResidue p)

theorem dworkTorusPower_norm (x : J → Fˣ) (w : J →₀ ℕ) : ‖dworkTorusPower p j x w‖≤1 := by
  rw [dworkTorusPower,norm_prod]
  apply prod_le_one₀ (fun i _ ↦ norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (dworkLiftValue_norm p j _)

theorem dworkTorus_coefficient_trace (G : MvPowerSeries J (PadicComplex p)) {ρ : ℝ}
    (pos : 0≤ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) :
    (∑ x : J → Fˣ,∑' w,coeff w G*dworkTorusPower p j x w)=
      ((Fintype.card F-1:ℕ):PadicComplex p)^Fintype.card J*
        ∑' w : J →₀ ℕ,if ∀ i,Fintype.card F-1∣w i then coeff w G else 0 := by
  classical
  have sm (x : J → Fˣ) : Summable (fun w ↦ coeff w G*dworkTorusPower p j x w) := by
    apply dworkSummable_of_weight dworkWeight dworkWeight_finite pos small
    intro w
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (dworkTorusPower_norm p j x w)).trans (bound w)
  rw [←Summable.tsum_finsetSum (fun x _ ↦ sm x),←tsum_mul_left]
  apply tsum_congr
  intro w
  rw [←mul_sum,dworkTorusPower_sum]
  split_ifs <;> simp [mul_comm]

end DimensionGrowth.BettiPhaseGraph
