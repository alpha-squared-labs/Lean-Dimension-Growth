/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkExteriorStep
import Mathlib.Tactic

/-! Exterior minor estimates for arbitrarily many distinct p-Frobenius
steps. The intermediate lattice weights cancel before taking limits. -/
@[expose] public noncomputable section
open Finset MvPowerSeries IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [NormedField K] [IsUltrametricDist K]

theorem dworkRowMinor_basis_weight (c r : I → J →₀ ℕ) {ρ : ℝ} (pos : 0<ρ) :
    ‖dworkRowMinor r (fun j ↦ monomial (c j) (1:K))‖*ρ^(∑ i,dworkWeight (c i))≤ρ^(∑ i,dworkWeight (r i)) := by
  classical
  apply (le_div_iff₀ (by positivity : 0<ρ^(∑ i,dworkWeight (c i)))).mp
  rw [dworkRowMinor,Matrix.det_apply]
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro σ _
  simp only [Matrix.of_apply,coeff_monomial]
  by_cases matchAll : ∀ i,r (σ i)=c i
  · have same : (∑ i,dworkWeight (r i))=∑ i,dworkWeight (c i) :=
      (Equiv.sum_comp σ (fun i ↦ dworkWeight (r i))).symm.trans (sum_congr rfl (fun i _ ↦ congrArg _ (matchAll i)))
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sign | sign <;> simp [sign,matchAll,same,pos.ne']
  · obtain ⟨i,hi⟩ := not_forall.mp matchAll
    have zero : (∏ i,if r (σ i)=c i then (1:K) else 0)=0 := prod_eq_zero (mem_univ i) (ite_eq_right hi)
    rw [zero,smul_zero,norm_zero]
    positivity

def dworkFrobeniusSequence (p : ℕ) (G : ℕ → MvPowerSeries J K) (H : MvPowerSeries J K) : ℕ → MvPowerSeries J K
  | 0 => H
  | m+1 => dworkFrobenius p (G m) (dworkFrobeniusSequence p G H m)

theorem dworkRowMinor_sequence {p : ℕ} (hp : 1≤p) (G : ℕ → MvPowerSeries J K) {ρ : ℝ} (pos : 0<ρ)
    (bound : ∀ l,DworkCoefficientBound ρ (G l)) {Y C : ℝ} (yp : 0<Y) (cp : 0≤C)
    (cap : ∀ r : I → J →₀ ℕ,Function.Injective r → ρ^((p-1)*∑ i,dworkWeight (r i))*Y^Fintype.card I≤C)
    (c r : I → J →₀ ℕ) (inj : Function.Injective r) (m : ℕ) :
    ‖dworkRowMinor r (fun j ↦ dworkFrobeniusSequence p G (monomial (c j) 1) m)‖*
      (ρ^(∑ i,dworkWeight (c i))*(Y^Fintype.card I)^m)≤C^m*ρ^(∑ i,dworkWeight (r i)) := by
  induction m generalizing r with
  | zero => simpa [dworkFrobeniusSequence] using (dworkRowMinor_basis_weight (K:=K) c r pos)
  | succ m ih =>
    have h := dworkRowMinor_step_bound hp pos (bound m)
      (H:=fun j ↦ dworkFrobeniusSequence p G (monomial (c j) 1) m)
      (W:=ρ^(∑ i,dworkWeight (c i))*(Y^Fintype.card I)^m) (L:=C^m) (by positivity)
      (pow_nonneg cp m) yp cp cap ih r inj
    simpa only [dworkFrobeniusSequence,pow_succ C,pow_succ (Y^Fintype.card I),mul_assoc] using h

end DimensionGrowth.BettiPhaseGraph
