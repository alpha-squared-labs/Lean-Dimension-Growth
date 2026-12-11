/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFrobeniusIteration
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkMatrixMinors
import Mathlib.Tactic

/-! A row expansion of each finite minor of a composite Frobenius.
Repeated intermediate lattice points cancel by alternation. All sums
in a single extraction step are finite coefficient antidiagonals. -/
@[expose] public noncomputable section
open Finset MvPowerSeries IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {I J K : Type} [Fintype I] [DecidableEq I] [NormedField K]

def dworkRowMinor (r : I → J →₀ ℕ) (H : I → MvPowerSeries J K) :=
  (Matrix.of (fun i j ↦ coeff (r i) (H j))).det

theorem dworkRowMinor_repeat (r : I → J →₀ ℕ) (H : I → MvPowerSeries J K) (collision : ¬Function.Injective r) :
    dworkRowMinor r H=0 := by
  obtain ⟨i,j,same,ne⟩ := Function.not_injective_iff.mp collision
  exact Matrix.det_zero_of_row_eq ne (by ext k; simp [same])

theorem dworkRowMinor_step (p : ℕ) (G : MvPowerSeries J K) (r : I → J →₀ ℕ) (H : I → MvPowerSeries J K) :
    dworkRowMinor r (fun j ↦ dworkFrobenius p G (H j))=
      ∑ a∈Fintype.piFinset (fun i ↦ antidiagonal (p • r i)),
        (∏ i,coeff (a i).1 G)*dworkRowMinor (fun i ↦ (a i).2) H := by
  classical
  let T := Matrix.detRowAlternating (R:=K) (n:=I) |>.toMultilinearMap
  let v (i : I) (a : (J →₀ ℕ)×(J →₀ ℕ)) := coeff a.1 G • (fun j ↦ coeff a.2 (H j))
  have rows (i : I) : (fun j ↦ coeff (r i) (dworkFrobenius p G (H j)))=
      ∑ a∈antidiagonal (p • r i),v i a := by
    ext j
    simp [dworkFrobenius,coeff_mul,v,Finset.sum_apply]
  change T (fun i j ↦ coeff (r i) (dworkFrobenius p G (H j)))=_
  rw [funext rows]
  rw [T.map_sum_finset]
  apply sum_congr rfl
  intro a _
  exact T.map_smul_univ _ _

variable [Fintype J] [IsUltrametricDist K]

theorem dworkRowMinor_step_bound {p : ℕ} (prime : 1≤p) {G : MvPowerSeries J K} {ρ : ℝ}
    (pos : 0<ρ) (hG : DworkCoefficientBound ρ G) {H : I → MvPowerSeries J K}
    {W L Y C : ℝ} (wp : 0<W) (lp : 0≤L) (yp : 0<Y) (cp : 0≤C)
    (cap : ∀ r : I → J →₀ ℕ,Function.Injective r →
      ρ^((p-1)*∑ i,dworkWeight (r i))*Y^Fintype.card I≤C)
    (prev : ∀ r : I → J →₀ ℕ,Function.Injective r →
      ‖dworkRowMinor r H‖*W≤L*ρ^(∑ i,dworkWeight (r i))) (r : I → J →₀ ℕ) (inj : Function.Injective r) :
    ‖dworkRowMinor r (fun j ↦ dworkFrobenius p G (H j))‖*(W*Y^Fintype.card I)≤
      (L*C)*ρ^(∑ i,dworkWeight (r i)) := by
  classical
  let w (s : I → J →₀ ℕ) := ∑ i,dworkWeight (s i)
  have den : 0<W*Y^Fintype.card I := by positivity
  rw [dworkRowMinor_step]
  apply (le_div_iff₀ den).mp
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro a ha
  let s (i : I) := (a i).2
  by_cases distinct : Function.Injective s
  · let v (i : I) := (a i).1
    let P := ∏ i,coeff (v i) G
    have wt (i : I) : dworkWeight (v i)+dworkWeight (s i)=p*dworkWeight (r i) := by
      rw [←dworkWeight_add,show v i+s i=p • r i from mem_antidiagonal.mp (Fintype.mem_piFinset.mp ha i),dworkWeight_smul]
    have prod : ‖P‖*ρ^(w s)≤ρ^(p*w r) := by
      have h := prod_le_prod₀ (s:=(univ : Finset I))
        (f:=fun i ↦ ‖coeff (v i) G‖*ρ^(dworkWeight (s i))) (g:=fun i ↦ ρ^(p*dworkWeight (r i)))
        (fun i _ ↦ by positivity) (fun i _ ↦ by rw [←wt,pow_add]; gcongr; exact hG _)
      simpa only [P,w,prod_mul_distrib,←norm_prod,prod_pow_eq_pow_sum,←Finset.mul_sum] using h
    apply (le_div_iff₀ den).mpr
    change ‖P*dworkRowMinor s H‖*(W*Y^Fintype.card I)≤_
    rw [norm_mul]
    calc
      _ = ‖P‖*(‖dworkRowMinor s H‖*W)*Y^Fintype.card I := by ring
      _ ≤ ‖P‖*(L*ρ^(w s))*Y^Fintype.card I := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (prev s distinct) (norm_nonneg _)) (by positivity)
      _ = L*(‖P‖*ρ^(w s))*Y^Fintype.card I := by ring
      _ ≤ L*ρ^(p*w r)*Y^Fintype.card I := by gcongr
      _ = L*(ρ^((p-1)*w r)*Y^Fintype.card I)*ρ^(w r) := by
        rw [show p*w r=(p-1)*w r+w r by rw [←Nat.succ_mul,show (p-1).succ=p by omega],pow_add]; ring
      _ ≤ _ := by gcongr; exact cap r inj
  · change ‖_*dworkRowMinor s H‖≤_
    rw [dworkRowMinor_repeat s H distinct,mul_zero,norm_zero]
    positivity

end DimensionGrowth.BettiPhaseGraph
