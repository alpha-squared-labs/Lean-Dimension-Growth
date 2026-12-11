/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! The algebraic Padé criterion for rationality. If at every large
size n an approximant of degree < n agrees through order 2n-1,
consecutive approximants represent the same rational function. -/
@[expose] public noncomputable section
open PowerSeries Filter
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [Field K]

def DworkRationalSeries (F : PowerSeries K) : Prop :=
  ∃ P Q : Polynomial K,Q≠0 ∧ F*(Q : PowerSeries K)=(P : PowerSeries K)

def DworkPadeApprox (F : PowerSeries K) (n : ℕ) (P Q : Polynomial K) : Prop :=
  Q≠0 ∧ P.natDegree<n ∧ Q.natDegree<n ∧ (PowerSeries.X : PowerSeries K)^(2*n) ∣ F*Q-P

private theorem polynomial_order (P : Polynomial K) (nz : P≠0) :
    (P : PowerSeries K).order≤(P.natDegree:ℕ∞) := by
  apply order_le
  simpa only [Polynomial.coeff_coe,Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr nz

private theorem pade_step {F : PowerSeries K} {n : ℕ} {P Q U V : Polynomial K}
    (h : DworkPadeApprox F n P Q) (k : DworkPadeApprox F (n+1) U V) : P*V=U*Q := by
  have vg : (PowerSeries.X : PowerSeries K)^(2*n) ∣ F*V-U :=
    (pow_dvd_pow _ (show 2*n≤2*(n+1) by omega)).trans k.2.2.2
  have d := dvd_sub (dvd_mul_of_dvd_left vg (Q : PowerSeries K)) (dvd_mul_of_dvd_left h.2.2.2 (V : PowerSeries K))
  have eqn : (F*V-U)*Q-(F*Q-P)*V=((P*V-U*Q : Polynomial K) : PowerSeries K) := by
    simp only [Polynomial.coe_sub,Polynomial.coe_mul]; ring
  rw [eqn] at d
  by_contra diff
  have live := sub_ne_zero.mpr diff
  have le := polynomial_order (P*V-U*Q) live
  have lo := nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp d)
  have high := Polynomial.natDegree_sub_le (P*V) (U*Q)
  have ha := Polynomial.natDegree_mul_le (p:=P) (q:=V)
  have hb := Polynomial.natDegree_mul_le (p:=U) (q:=Q)
  have bad : 2*n≤(P*V-U*Q).natDegree := by exact_mod_cast lo.trans le
  obtain ⟨_,p,q,_⟩ := h
  obtain ⟨_,u,v,_⟩ := k
  omega

theorem dworkRational_of_pade {F : PowerSeries K}
    (eventual : ∀ᶠ n : ℕ in atTop,∃ P Q,DworkPadeApprox F n P Q) : DworkRationalSeries F := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventual
  choose P Q h using (fun k : ℕ ↦ hN (N+k) (Nat.le_add_right ..))
  have equal (k : ℕ) : P 0*Q k=P k*Q 0 := by
    induction k with
    | zero => rfl
    | succ k prev =>
      have step := pade_step (h k) (h (k+1))
      apply mul_right_cancel₀ (h k).1
      linear_combination Q (k+1)*prev+Q 0*step
  refine ⟨P 0,Q 0,(h 0).1,?_⟩
  by_contra diff
  let E : PowerSeries K := F*Q 0-P 0
  have ne : E≠0 := sub_ne_zero.mpr diff
  let l := E.order.toNat
  let n := N+l+1
  have hbig := h (l+1)
  have hi : (PowerSeries.X : PowerSeries K)^(2*n) ∣ E*Q (l+1) := by
    have eqn : E*Q (l+1)=(F*Q (l+1)-P (l+1))*Q 0 := by
      have cr := congrArg (fun z : Polynomial K ↦ (z : PowerSeries K)) (equal (l+1))
      simp only [Polynomial.coe_mul] at cr
      unfold E
      linear_combination -cr
    rw [eqn]
    exact dvd_mul_of_dvd_left hbig.2.2.2 _
  have lo := nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hi)
  rw [order_mul,←coe_toNat_order ne] at lo
  have bound := add_le_add_right (polynomial_order (Q (l+1)) hbig.1) (l:ℕ∞)
  have num : 2*n≤l+(Q (l+1)).natDegree := by exact_mod_cast lo.trans bound
  have less := hbig.2.2.1
  dsimp [n] at num
  omega

end DimensionGrowth.BettiPhaseGraph
