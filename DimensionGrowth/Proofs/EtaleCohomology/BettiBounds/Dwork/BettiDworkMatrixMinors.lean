/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkSplittingProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The p-Frobenius extraction matrix and the bound for each of its
finite principal minors in the pure case of Adolphson–Sperber §4. -/
@[expose] public noncomputable section
open Finset MvPowerSeries IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [Fintype J] [NormedField K] [IsUltrametricDist K]

def dworkMatrixEntry (p : ℕ) (F : MvPowerSeries J K) (i j : J →₀ ℕ) : K :=
  if j≤p • i then coeff (p • i-j) F else 0

omit [IsUltrametricDist K] in
theorem dworkMatrixEntry_bound {ρ : ℝ} (hr : 0≤ρ) {F : MvPowerSeries J K} (hF : DworkCoefficientBound ρ F)
    (p : ℕ) (i j : J →₀ ℕ) : ‖dworkMatrixEntry p F i j‖*ρ^(dworkWeight j)≤ρ^(p*dworkWeight i) := by
  unfold dworkMatrixEntry
  split_ifs with hit
  · have eq := congrArg dworkWeight (tsub_add_cancel_of_le hit)
    rw [dworkWeight_add,dworkWeight_smul] at eq
    rw [←eq,pow_add]
    exact mul_le_mul_of_nonneg_right (hF _) (pow_nonneg hr _)
  · simpa using pow_nonneg hr (p*dworkWeight i)

/-- The total column weight cancels on a principal minor. Its norm
has an exponent proportional to the sum of the lattice weights. -/
theorem dworkPrincipalMinor_bound {ρ : ℝ} (hr : 0<ρ) {F : MvPowerSeries J K} (hF : DworkCoefficientBound ρ F)
    (p : ℕ) (hp : 1≤p) {I : Type} [Fintype I] [DecidableEq I] (x : I → J →₀ ℕ) :
    ‖(Matrix.of (fun i j : I ↦ dworkMatrixEntry p F (x i) (x j))).det‖≤ρ^((p-1)*∑ i,dworkWeight (x i)) := by
  let w (i : I) := dworkWeight (x i)
  let A (i j : I) := dworkMatrixEntry p F (x i) (x j)
  have permutation (σ : Equiv.Perm I) : ‖∏ i,A (σ i) i‖≤ρ^((p-1)*∑ i,w i) := by
    have products := Finset.prod_le_prod₀ (s:=(univ : Finset I))
      (f:=fun i ↦ ‖A (σ i) i‖*ρ^(w i)) (g:=fun i ↦ ρ^(p*w (σ i)))
      (fun i _ ↦ by positivity) (fun i _ ↦ dworkMatrixEntry_bound hr.le hF p (x (σ i)) (x i))
    rw [prod_mul_distrib,←norm_prod,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,←Finset.mul_sum,
      Equiv.sum_comp σ w] at products
    apply le_of_mul_le_mul_right _ (show 0<ρ^(∑ i,w i) by positivity)
    rw [←pow_add,show (p-1)*(∑ i,w i)+(∑ i,w i)=p*(∑ i,w i) by
      have e : p-1+1=p := by omega
      simpa only [Nat.add_mul,one_mul] using congrArg (fun u ↦ u*(∑ i,w i)) e]
    exact products
  rw [Matrix.det_apply]
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simpa [h,A,w,Matrix.of_apply] using permutation σ

end DimensionGrowth.BettiPhaseGraph
