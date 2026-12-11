/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! Nonopposite scalar pairs over a radial line of the ternary square
model. The unrestricted sum in the second scalar is linear. Restoring
the exclusions costs at most three terms per ordinary parameter. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

/-- The condition on an affine endpoint line (x=t p) holds before either
endpoint is removed. The parameters `u` and `w` are the two coefficients
of the phase after using the scalar equation. -/
def sixTernaryRadialSlice (ψ : AddChar k ℂ) (a u w t : k) : ℂ :=
  ∑ r : k, ∑ b : k, if b*r*(b+r)≠0 ∧ b*t^2+r*(t+1)^2= -a
    then ψ (r*(t+1)^2*u+t*w) else 0

omit [Field k] in
private theorem singleScalarSum (r : k) (z : ℂ) (P : k → Prop) [DecidablePred P] :
    (∑ b : k, if P b ∧ b=r then z else 0) = if P r then z else 0 := by
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ ne
    rw [ite_eq_right (fun h ↦ ne h.2)]
  · simp

private theorem radialSlice_elim (ψ : AddChar k ℂ) (a u w t : k) (nt : t≠0) :
    sixTernaryRadialSlice ψ a u w t = ∑ r : k,
      let b := (-a-r*(t+1)^2)/t^2
      if b*r*(b+r)≠0 then ψ (r*(t+1)^2*u+t*w) else 0 := by
  unfold sixTernaryRadialSlice
  apply Finset.sum_congr rfl
  intro r _
  have eq (b : k) : b*t^2+r*(t+1)^2= -a ↔ b=(-a-r*(t+1)^2)/t^2 := by
    rw [eq_div_iff (pow_ne_zero 2 nt),eq_sub_iff_add_eq]
  simp_rw [eq]
  exact singleScalarSum _ _ _

private theorem radialSlice_le_card (ψ : AddChar k ℂ) (a u w t : k) :
    ‖sixTernaryRadialSlice ψ a u w t‖ ≤ (Fintype.card k:ℝ) := by
  by_cases nt : t=0
  · subst t
    simp only [sixTernaryRadialSlice,zero_pow (by decide : 2≠0),mul_zero,zero_add,one_pow,mul_one,zero_mul,add_zero]
    rw [Finset.sum_eq_single (-a)]
    · apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _ : k, (1:ℝ) := Finset.sum_le_sum (fun b _ ↦ by split_ifs <;> simp [AddChar.norm_apply])
        _ = _ := by simp
    · intro r _ nr
      simp [nr]
    · simp
  · rw [radialSlice_elim ψ a u w t nt]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ : k, (1:ℝ) := Finset.sum_le_sum (fun r _ ↦ by dsimp only; split_ifs <;> simp [AddChar.norm_apply])
      _ = _ := by simp

private theorem radialSlice_difference (ψ : AddChar k ℂ) (a u w t : k) (nt : t≠0)
    (ny : t+1≠0) (nz : t^2-(t+1)^2≠0) :
    ‖sixTernaryRadialSlice ψ a u w t - ∑ r : k, ψ (r*(t+1)^2*u+t*w)‖ ≤ 3 := by
  let B (r : k) := (-a-r*(t+1)^2)/t^2
  let E : Finset k := {0, -a/(t+1)^2, a/(t^2-(t+1)^2)}
  have kept (r : k) (off : r∉E) : B r*r*(B r+r)≠0 := by
    have cut : B r*t^2+r*(t+1)^2 = -a := by
      dsimp [B]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 nt)]; ring
    have nr : r≠0 := fun hr ↦ off (by simp [E,hr])
    have nb : B r≠0 := by
      intro z
      rw [z,zero_mul,zero_add] at cut
      exact off (by simp [E,(eq_div_iff (pow_ne_zero 2 ny)).mpr cut])
    have sum : B r+r≠0 := by
      intro z
      rw [add_eq_zero_iff_eq_neg.mp z] at cut
      have val : r=a/(t^2-(t+1)^2) := (eq_div_iff nz).mpr (by linear_combination -cut)
      exact off (by simp [E,val])
    exact mul_ne_zero (mul_ne_zero nb nr) sum
  rw [radialSlice_elim ψ a u w t nt,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ r : k, (if r∈E then (1:ℝ) else 0) := Finset.sum_le_sum (fun r _ ↦ by
      change ‖(if B r*r*(B r+r)≠0 then _ else 0)-_‖≤_
      by_cases on : r∈E
      · split_ifs <;> simp_all [AddChar.norm_apply]
      · simp [on,kept r on])
    _ = (E.card:ℝ) := by simp
    _ ≤ 3 := by exact_mod_cast (Finset.card_le_three : E.card≤3)

private theorem radialUnrestricted (ψ : AddChar k ℂ) (nt : ψ≠1) (u w : k) (off : u≠0 ∨ w≠0) :
    ‖∑ t : k, ∑ r : k, ψ (r*(t+1)^2*u+t*w)‖ ≤ (Fintype.card k:ℝ) := by
  have sum (t : k) : (∑ r : k, ψ (r*(t+1)^2*u+t*w)) =
      (if (t+1)^2*u=0 then (Fintype.card k:ℂ) else 0)*ψ (t*w) := by
    simp_rw [AddChar.map_add_eq_mul,←Finset.sum_mul,show ∀ r : k, r*(t+1)^2*u=((t+1)^2*u)*r from fun r ↦ by ring]
    rw [sum_char_mul ψ nt]
  simp_rw [sum]
  by_cases zero : u=0
  · have nw : w≠0 := off.resolve_left (not_not.mpr zero)
    simp only [zero,mul_zero,ite_true,←Finset.mul_sum,mul_comm _ w,sum_char_mul ψ nt,nw,ite_false,norm_zero]
    positivity
  · rw [Finset.sum_eq_single (-1)]
    · simp [AddChar.norm_apply]
    · intro t _ ne
      simp [zero,show t+1≠0 from fun h ↦ ne (eq_neg_of_add_eq_zero_left h)]
    · simp

/-- If either radial coefficient of the reduced phase is nonzero, the
complete two-parameter fibre contributes at most `10q` before the factor
`q⁴`. This includes the endpoint values `t=0,-1`. -/
theorem sixTernary_radialScalarSum (ψ : AddChar k ℂ) (nt : ψ≠1) [NeZero (2:k)] (a u w : k)
    (off : u≠0 ∨ w≠0) :
    ‖∑ t : k, sixTernaryRadialSlice ψ a u w t‖ ≤ 10*(Fintype.card k:ℝ) := by
  let q := (Fintype.card k:ℝ)
  let S (t : k) := sixTernaryRadialSlice ψ a u w t
  let L (t : k) := ∑ r : k, ψ (r*(t+1)^2*u+t*w)
  let E : Finset k := {0,-1,-1/2}
  have small (t : k) (ne : t∉E) : ‖S t-L t‖≤3 := by
    have n₀ : t≠0 := fun h ↦ ne (by simp [E,h])
    have n₁ : t+1≠0 := fun h ↦ ne (by simp [E,eq_neg_of_add_eq_zero_left h])
    have dif : t^2-(t+1)^2≠0 := by
      intro h
      have eq : t = -1/2 := (eq_div_iff (NeZero.ne (2:k))).mpr (by linear_combination -h)
      exact ne (by simp [E,eq])
    exact radialSlice_difference ψ a u w t n₀ n₁ dif
  have rough (t : k) : ‖S t-L t‖≤2*q := by
    apply (norm_sub_le _ _).trans
    have cap : ‖L t‖≤q := (norm_sum_le ..).trans_eq (by simp [q,AddChar.norm_apply])
    linarith [radialSlice_le_card ψ a u w t]
  have total : ‖(∑ t, S t) - ∑ t, L t‖≤9*q := by
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ t : k, ((if t∈E then 2*q else 0)+3) := Finset.sum_le_sum (fun t _ ↦ by
        by_cases hit : t∈E
        · simp only [hit,ite_true]; linarith [rough t]
        · simpa only [hit,ite_false,zero_add] using small t hit)
      _ = (E.card:ℝ)*(2*q)+q*3 := by simp [q,Finset.sum_add_distrib,nsmul_eq_mul]
      _ ≤ 9*q := by
        have card : E.card≤3 := Finset.card_le_three
        have cap : (E.card:ℝ)≤3 := Nat.cast_le.mpr card
        nlinarith [mul_le_mul_of_nonneg_right cap (show 0≤q from Nat.cast_nonneg _)]
  have split := norm_add_le ((∑ t, S t)-∑ t,L t) (∑ t,L t)
  rw [sub_add_cancel] at split
  exact split.trans ((add_le_add total (radialUnrestricted ψ nt u w off)).trans_eq (by dsimp only [q];ring))

end DimensionGrowth
