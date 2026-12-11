/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFinitePowers
import Mathlib.Tactic

/-! The power trace of the infinite Frobenius is the limit of the
actual finite matrix power traces. The diagonal has uniform geometric
decay independently of the truncation and the positive power. -/
@[expose] public noncomputable section
open Finset Filter MvPowerSeries IsUltrametricDist
open scoped Topology Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [Fintype J] [NormedField K] [IsUltrametricDist K]
omit [Fintype J] in
theorem dworkFinitePower_weight {I : Type} [Fintype I] [DecidableEq I] (w : I → ℕ)
    {ρ : ℝ} (pos : 0<ρ) (small : ρ≤1) {q : ℕ} (large : 1≤q) (M : Matrix I I K)
    (bound : ∀ i j,‖M i j‖*ρ^(w j)≤ρ^(q*w i)) (n : ℕ) (i j : I) :
    ‖(M^(n+1)) i j‖*ρ^(w j)≤ρ^(q*w i) := by
  induction n generalizing i j with
  | zero => simpa using bound i j
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply (le_div_iff₀ (by positivity : 0<ρ^(w j))).mp
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro k _
    apply (le_div_iff₀ (by positivity : 0<ρ^(w j))).mpr
    rw [norm_mul,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (ih k j) (norm_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left _ (norm_nonneg _)).trans (bound i k)
    exact pow_le_pow_of_le_one pos.le small (Nat.le_mul_of_pos_left _ (by omega))

variable [CompleteSpace K]

/-- A common vanishing bound and eventual agreement at each coordinate
allow passage to the limit through an ultrametric sum. -/
theorem dworkTsum_stabilizes {A B : Type} {l : Filter B} [NeBot l] (w : A → ℕ)
    (finite : ∀ n,{i | w i<n}.Finite) {ρ : ℝ} (pos : 0≤ρ) (small : ρ<1)
    (g : B → A → K) (f : A → K) (bound : ∀ b a,‖g b a‖≤ρ^(w a))
    (stable : ∀ a,∀ᶠ b in l,g b a=f a) :
    Tendsto (fun b ↦ ∑' a,g b a) l (𝓝 (∑' a,f a)) := by
  have h (a : A) : ‖f a‖≤ρ^(w a) := by
    obtain ⟨b,hb⟩ := (stable a).exists
    simpa only [←hb] using bound b a
  have s := dworkSummable_of_weight w finite pos small f h
  have t b := dworkSummable_of_weight w finite pos small (g b) (bound b)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one pos small).eventually (gt_mem_nhds ep)).exists
  have early := (eventually_all_finset (finite n).toFinset).mpr (fun a _ ↦ stable a)
  filter_upwards [early] with b agree
  rw [dist_eq_norm,←(t b).tsum_sub s]
  apply lt_of_le_of_lt _ hn
  apply le_of_tendsto (((t b).sub s).hasSum.norm)
  apply Eventually.of_forall
  intro T
  apply norm_sum_le_of_forall_le_of_nonneg (pow_nonneg pos n)
  intro a _
  by_cases low : w a<n
  · simp [agree a ((finite n).mem_toFinset.mpr low),pow_nonneg pos n]
  · have ub := pow_le_pow_of_le_one pos small.le (le_of_not_gt low)
    exact (show ‖g b a-f a‖≤max ‖g b a‖ ‖f a‖ by simpa [sub_eq_add_neg] using norm_add_le_max (g b a) (-f a)).trans
      (max_le ((bound b a).trans ub) ((h a).trans ub))

theorem dworkFiniteTrace_limit {q : ℕ} (large : 1<q) {G : MvPowerSeries J K}
    {ρ : ℝ} (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) (m : ℕ) :
    Tendsto (fun T ↦ ((dworkFiniteMatrix q G T)^(m+1)).trace) atTop
      (𝓝 (∑' w,coeff w ((dworkFrobenius q G)^[m+1] (monomial w 1)))) := by
  classical
  let g (T : Finset (J →₀ ℕ)) (w : J →₀ ℕ) := coeff w (dworkSectionIterate q G (monomial w 1) T (m+1))
  have diag (T w) : ‖g T w‖≤(ρ^(q-1))^(dworkWeight w) := by
    dsimp only [g]
    rw [dworkSectionIterate_basis]
    split_ifs with hw
    · let i : T := ⟨w,hw⟩
      have h := dworkFinitePower_weight (fun j : T ↦ dworkWeight j.val) pos small.le large.le
        (dworkFiniteMatrix q G T) (fun a b ↦ dworkMatrixEntry_bound pos.le bound q a.val b.val) m i i
      apply le_of_mul_le_mul_right _ (show 0<ρ^(dworkWeight w) by positivity)
      rw [←pow_mul,←pow_add,←Nat.succ_mul,show (q-1).succ=q by omega]
      exact h
    · simpa using pow_nonneg (pow_nonneg pos.le _) (dworkWeight w)
  have tr (T : Finset (J →₀ ℕ)) : ∑' w,g T w=((dworkFiniteMatrix q G T)^(m+1)).trace := by
    rw [tsum_eq_sum (s:=T) (fun w hw ↦ by simp [g,dworkSectionIterate_basis,hw])]
    change _=∑ i : T,_
    rw [←sum_attach T]
    apply sum_congr rfl
    intro i _
    simp [g,dworkSectionIterate_basis,i.property]
  simp_rw [←tr]
  exact dworkTsum_stabilizes dworkWeight dworkWeight_finite (pow_nonneg pos.le _)
    (pow_lt_one₀ pos.le small (by omega : q-1≠0)) g _ diag
    (fun w ↦ dworkSectionIterate_stabilizes q G (monomial w 1) (m+1) w)

end DimensionGrowth.BettiPhaseGraph
