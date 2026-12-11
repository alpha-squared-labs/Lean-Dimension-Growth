/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPadeArithmetic
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPadeDisc
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPadeKernel
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkNormProduct
import Mathlib.Tactic

/-! A number-field series with integral coefficients, exponential growth
under all complex embeddings, and a meromorphic continuation to every
p-adic disc is rational over the original number field. -/
@[expose] public noncomputable section
open PowerSeries Finset Filter
open scoped Classical Topology
namespace DimensionGrowth.BettiPhaseGraph

def DworkMeromorphicDiscs {K : Type} [NormedField K] (F : PowerSeries K) : Prop :=
  ∀ A : ℝ,1≤A → ∃ (R M : ℝ) (H G : PowerSeries K), A≤R ∧ 0≤M ∧ constantCoeff H=1 ∧ H*F=G ∧
    (∀ i,‖coeff i H‖*R^i≤M) ∧ (∀ i,‖coeff i G‖*R^i≤M)

theorem dworkRationalityCriterion {E : Type} [Field E] [NumberField E] (p : ℕ) [Fact p.Prime]
    (u : E →ₐ[ℚ] PadicComplex p) (F : PowerSeries E) (integers : ∀ i,IsIntegral ℤ (coeff i F))
    {C : ℝ} (large : 1≤C) (arch : ∀ (v : E →ₐ[ℚ] ℂ) i,‖v (coeff i F)‖≤C^i)
    (mero : DworkMeromorphicDiscs (PowerSeries.map u.toRingHom F)) : DworkRationalSeries F := by
  classical
  let A := ((2*C)^4)^Fintype.card (E →ₐ[ℚ] ℂ)
  have a1 : 1≤A := one_le_pow₀ (one_le_pow₀ (by linarith : 1≤2*C))
  have ap : 0<A := zero_lt_one.trans_le a1
  obtain ⟨R,M,H,G,r,mp,one,quot,h,g⟩ := mero (2*A) (by linarith)
  have rp : 0<R := by linarith
  have big : ∀ᶠ n : ℕ in atTop,M^2<(2:ℝ)^n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_gt_atTop _
  apply dworkRational_of_padeDet
  filter_upwards [big,eventually_ge_atTop 1] with n enough hn
  by_contra nz
  let D := dworkPadeDet F n
  have global := dworkIntegral_normProduct p u (dworkPadeDet_integral F integers n) nz
  have inf (v : E →ₐ[ℚ] ℂ) : ‖v D‖≤((2*C)^4)^(n*n) := by
    rw [show v D=dworkPadeDet (PowerSeries.map v.toRingHom F) n from dworkPadeDet_map ..]
    apply dworkPadeDet_archimedean _ large
    intro i
    simpa using arch v i
  have prod : (∏ v : E →ₐ[ℚ] ℂ,‖v D‖)≤A^(n*n) := by
    have h := prod_le_prod₀ (s:=(univ : Finset (E →ₐ[ℚ] ℂ))) (fun v _ ↦ norm_nonneg (v D))
      (fun v _ ↦ inf v)
    simp only [prod_const,card_univ] at h
    exact h.trans_eq (by dsimp [A]; simp only [←pow_mul]; congr 1 <;> ring)
  have lo : 1≤A^(n*n)*‖u D‖ := global.trans (mul_le_mul_of_nonneg_right prod (norm_nonneg _))
  have hi := dworkPadeDet_disc quot one rp mp h g n
  rw [←dworkPadeDet_map] at hi
  have pw : (2*A)^(n*n)≤A^(n*n)*M^(n+n) := calc
    _ ≤ R^(n*n) := pow_le_pow_left₀ (by positivity) r _
    _ ≤ (A^(n*n)*‖u D‖)*R^(n*n) := le_mul_of_one_le_left (by positivity) lo
    _ = A^(n*n)*(‖u D‖*R^(n*n)) := mul_assoc .. 
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (pow_nonneg ap.le _)
  rw [mul_pow,mul_comm (A^(n*n))] at pw
  have conflict := (mul_le_mul_iff_left₀ (pow_pos ap (n*n))).mp pw
  have strict : M^(n+n)<(2:ℝ)^(n*n) := by
    rw [show n+n=2*n by omega,pow_mul,pow_mul]
    exact pow_lt_pow_left₀ enough (by positivity) (by omega)
  exact strict.not_ge conflict

end DimensionGrowth.BettiPhaseGraph
