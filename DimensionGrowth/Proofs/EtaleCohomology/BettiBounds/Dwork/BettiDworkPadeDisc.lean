/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPadeMatrix
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic

/-! The nonarchimedean Padé estimate has quadratic decay in the size.
A common bound M on numerator and denominator at radius R gives
|det_n| R^(n^2) ≤ M^(2n). -/
@[expose] public noncomputable section
open Finset PowerSeries IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [NormedField K] [IsUltrametricDist K]

def dworkPadeShift {n : ℕ} (j : Fin (n+n)) : ℕ :=
  Sum.elim Fin.val Fin.val ((finSumFinEquiv (m:=n) (n:=n)).symm j)

theorem dworkPadeShift_sum (n : ℕ) :
    (∑ i : Fin (n+n),i.val)=n*n+∑ i : Fin (n+n),dworkPadeShift i := by
  have eqn (i : Fin n) : i.addNat n=i.natAdd n := by ext; simp [Nat.add_comm]
  have h₁ (i : Fin n) : dworkPadeShift (i.castAdd n)=i.val := by simp [dworkPadeShift]
  have h₂ (i : Fin n) : dworkPadeShift (i.natAdd n)=i.val := by simp only [dworkPadeShift,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr]
  have h₃ (i : Fin n) : dworkPadeShift (i.addNat n)=i.val := by rw [eqn,h₂]
  simp only [Fin.sum_univ_add,h₁,h₂,h₃,Fin.val_castAdd,Fin.val_addNat,Fin.val_natAdd,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

omit [IsUltrametricDist K] in
theorem dworkPade_entry_bound (H G : PowerSeries K) {R M : ℝ} (rp : 0<R) (mp : 0≤M)
    (h : ∀ i,‖coeff i H‖*R^i≤M) (g : ∀ i,‖coeff i G‖*R^i≤M) (n : ℕ) (i j : Fin (n+n)) :
    ‖dworkPadeMatrix H G n i j‖*R^i.val≤M*R^(dworkPadeShift j) := by
  have col (F : PowerSeries K) (hf : ∀ i,‖coeff i F‖*R^i≤M) (k : Fin n) :
      ‖coeff i.val (F*PowerSeries.X^k.val)‖*R^i.val≤M*R^k.val := by
    rw [coeff_mul_X_pow']
    split_ifs with le
    · calc
        _ = (‖coeff (i.val-k.val) F‖*R^(i.val-k.val))*R^k.val := by rw [mul_assoc,←pow_add,Nat.sub_add_cancel le]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hf _) (pow_nonneg rp.le _)
    · simp [mul_nonneg mp (pow_nonneg rp.le _)]
  unfold dworkPadeMatrix dworkPadeColumn dworkPadeShift
  rw [Matrix.of_apply]
  cases finSumFinEquiv.symm j with
  | inl k => exact col H h k
  | inr k => exact col G g k

theorem dworkPadeDet_disc {H G F : PowerSeries K} (quotient : H*F=G) (one : constantCoeff H=1)
    {R M : ℝ} (rp : 0<R) (mp : 0≤M) (h : ∀ i,‖coeff i H‖*R^i≤M)
    (g : ∀ i,‖coeff i G‖*R^i≤M) (n : ℕ) : ‖dworkPadeDet F n‖*R^(n*n)≤M^(n+n) := by
  rw [dworkPadeDet_quotient F H one,quotient,Matrix.det_apply]
  let A := dworkPadeMatrix H G n
  apply (le_div_iff₀ (pow_pos rp (n*n))).mp
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro σ _
  have term := prod_le_prod₀ (s:=(univ : Finset (Fin (n+n))))
    (f:=fun j ↦ ‖A (σ j) j‖*R^(σ j).val) (g:=fun j ↦ M*R^(dworkPadeShift j))
    (fun j _ ↦ by positivity) (fun j _ ↦ dworkPade_entry_bound H G rp mp h g n (σ j) j)
  simp only [prod_mul_distrib,←norm_prod,prod_pow_eq_pow_sum,prod_const,card_univ,Fintype.card_fin,
    Equiv.sum_comp σ Fin.val,dworkPadeShift_sum,pow_add] at term
  have bound : ‖∏ j,A (σ j) j‖*R^(n*n)≤M^(n+n) := by
    apply le_of_mul_le_mul_right _ (pow_pos rp (∑ j : Fin (n+n),dworkPadeShift j))
    simpa only [pow_add,mul_assoc] using term
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
    simpa [e,A] using (le_div_iff₀ (pow_pos rp (n*n))).mpr bound

end DimensionGrowth.BettiPhaseGraph
