/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisSums
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! On an independent common-factor pencil the endpoint masks remove
at most three values of the remaining binary scale. The other two
parameters are evaluated by linear orthogonality on quadratic rays. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def segreSplitRulingOpen (l d t : k) : Prop :=
  (d≠0 ∧ t≠0 ∧ t+1≠0) ∧ (l≠0 ∧ l+1≠0 ∧ l+t+1≠0)

def segreSplitRulingPhase (J D C d t : k) : k := d*J+t*D+t*(t+1)*C/d

private theorem rulingRay (ψ : AddChar k ℂ) (nt : ψ≠1) (J D C : k) (active : J≠0 ∨ D≠0 ∨ C≠0) :
    ‖∑ d : k,∑ t : k,if d≠0 ∧ t≠0 ∧ t+1≠0 then ψ (segreSplitRulingPhase J D C d t) else 0‖≤7*residueSize k := by
  let Y : Vec k 2 := ![0,1]
  let V : Vec k 2 := ![1,0]
  have ny : Y≠0 := fun z ↦ one_ne_zero (congrFun z 1)
  have mask (d t : k) : segreSplitAxisOpen Y V d (-t) ↔ d≠0 ∧ t≠0 ∧ t+1≠0 := by
    constructor
    · rintro ⟨nd,nt,t1,_,_⟩
      exact ⟨nd,neg_ne_zero.mp nt,fun eq ↦ t1 (by linear_combination -eq)⟩
    · rintro ⟨nd,nt,t1⟩
      refine ⟨nd,neg_ne_zero.mpr nt,fun eq ↦ t1 (by linear_combination -eq),?_,?_⟩ <;>
        intro eq <;> have c := congrFun eq 0 <;> simp [Y,V,Pi.sub_apply] at c <;> exact nd c
  have linear (d t : k) : segreSplitAxisPhase J (-D) (-C) d (-t)=segreSplitRulingPhase J D C d t := by
    dsimp [segreSplitAxisPhase,segreSplitRulingPhase];ring
  have sums (d : k) : (∑ t : k, if segreSplitAxisOpen Y V d t then ψ (segreSplitAxisPhase J (-D) (-C) d t) else 0)=
      ∑ t : k,if d≠0 ∧ t≠0 ∧ t+1≠0 then ψ (segreSplitRulingPhase J D C d t) else 0 := by
    rw [←Equiv.sum_comp (Equiv.neg k)]; exact Finset.sum_congr rfl fun t _ ↦ by
      change (if segreSplitAxisOpen Y V d (-t) then ψ (segreSplitAxisPhase J (-D) (-C) d (-t)) else _)=_
      exact ite_congr (propext (mask d t)) (fun _ ↦ congrArg ψ (linear d t)) (fun _ ↦ rfl)
  simpa only [sums] using segreSplitAxis_quadraticSum ψ nt Y V ny J (-D) (-C)
    (active.imp id (fun h ↦ h.imp neg_ne_zero.mpr neg_ne_zero.mpr))

/-- The entire punctured three-parameter sum has size O(q²) unless
all four original linear phase coefficients vanish simultaneously. -/
theorem segreSplitRuling_nonconstant (ψ : AddChar k ℂ) (nt : ψ≠1) (U J D C : k)
    (active : U≠0 ∨ J≠0 ∨ D≠0 ∨ C≠0) :
    ‖∑ l : k, ∑ d : k, ∑ t : k, if segreSplitRulingOpen l d t then ψ (l*U+segreSplitRulingPhase J D C d t) else 0‖
      ≤10*(residueSize k)^2 := by
  let q := residueSize k
  let P (l d t : k) := ψ (l*U+segreSplitRulingPhase J D C d t)
  let full (l d t : k) := if d≠0 ∧ t≠0 ∧ t+1≠0 then P l d t else 0
  let kept (l d t : k) := if segreSplitRulingOpen l d t then P l d t else 0
  have price (d t : k) : ‖∑ l : k, (kept l d t-full l d t)‖≤3 := by
    let bad : Finset k := {0,-1,-t-1}
    have same (l : k) (out : l∉bad) : kept l d t=full l d t := by
      have h : l≠0 ∧ l≠ -1 ∧ l≠ -t-1 := by simpa [bad] using out
      have h1 : l+1≠0 := fun eq ↦ h.2.1 (by linear_combination eq)
      have h2 : l+t+1≠0 := fun eq ↦ h.2.2 (by linear_combination eq)
      simp [kept,full,segreSplitRulingOpen,h.1,h1,h2]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ l : k,if l∈bad then (1:ℝ) else 0 := Finset.sum_le_sum fun l _ ↦ by
        by_cases mem : l∈bad
        · by_cases good : d≠0 ∧ t≠0 ∧ t+1≠0
          · by_cases room : l≠0 ∧ l+1≠0 ∧ l+t+1≠0 <;> simp [kept,full,segreSplitRulingOpen,mem,good,room,P,AddChar.norm_apply]
          · simp [kept,full,segreSplitRulingOpen,mem,good]
        · simp [mem,same l mem]
      _ = (bad.card:ℝ) := by simp
      _ ≤ 3 := Nat.cast_le.mpr (Finset.card_le_three : bad.card≤3)
  let F := ∑ l : k, ∑ d : k, ∑ t : k, full l d t
  let S := ∑ l : k, ∑ d : k, ∑ t : k, kept l d t
  have error : ‖S-F‖≤3*q^2 := by
    dsimp only [S,F]
    simp_rw [←Finset.sum_sub_distrib]
    rw [Finset.sum_comm];simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun l t ↦ kept l _ t-full l _ t)]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ : k,∑ _ : k,(3:ℝ) := Finset.sum_le_sum fun d _ ↦ (norm_sum_le ..).trans (Finset.sum_le_sum fun t _ ↦ price d t)
      _ = _ := by simp [q,residueSize];ring
  let T := ∑ d : k,∑ t : k,if d≠0 ∧ t≠0 ∧ t+1≠0 then ψ (segreSplitRulingPhase J D C d t) else 0
  have factor : F=(∑ l : k,ψ (U*l))*T := by
    dsimp only [F,T]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [full,P]
    split_ifs <;> simp [AddChar.map_add_eq_mul,mul_comm U l]
  have size : ‖F‖≤7*q^2 := by
    rw [factor,sum_char_mul ψ nt]
    by_cases nz : U=0
    · rw [ite_eq_left nz,norm_mul,Complex.norm_natCast]
      have h := rulingRay ψ nt J D C (active.resolve_left (not_not.mpr nz))
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by change q*(7*q)=7*q^2;ring)
    · rw [ite_eq_right nz,zero_mul,norm_zero];positivity
  change ‖S‖≤10*q^2
  calc
    _ = ‖(S-F)+F‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le ..
    _ ≤ _ := by linarith

end DimensionGrowth
