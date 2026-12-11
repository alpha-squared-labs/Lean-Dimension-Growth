/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! The scalar phase of a binary quadratic pencil on a rational source
ray is a quadratic polynomial divided by a linear polynomial, plus a
linear term. The pole is rational even for a nonsplit pencil. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Division about the simple pole produces a linear term, a constant
and a single reciprocal term. -/
theorem binaryPencil_rayDivision (A B C d e l s : k) (hd : d≠0) (openRay : d*s+e≠0) :
    let h := -e/d
    (A*s^2+B*s+C)/(d*s+e)+l*s =
      (A/d+l)*(s-h)+((A*h^2+B*h+C)/d)/(s-h)+((2*A*h+B)/d+l*h) := by
  dsimp only
  generalize eh : -e/d=h
  have rel := (eq_div_iff hd).mp eh.symm
  have den : d*s+e=d*(s-h) := by linear_combination rel
  have hz : s-h≠0 := fun eq ↦ openRay (by rw [den,eq,mul_zero])
  rw [den]
  field_simp [hd,hz]
  ring

/-- A nonzero numerator at the pole gives the sharp Kloosterman bound
on the whole ray with the pole deleted. Each additional deleted rational
parameter costs at most one. The linear coefficient may vanish. -/
theorem binaryPencil_rayKloosterman [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (A B C d e l : k) (hd : d≠0)
    (res : A*(-e/d)^2+B*(-e/d)+C≠0) (deleted : Finset k) :
    ‖∑ s : k, if d*s+e≠0 ∧ s∉deleted then ψ ((A*s^2+B*s+C)/(d*s+e)+l*s) else 0‖ ≤
      2*Real.sqrt (residueSize k)+deleted.card := by
  let h := -e/d
  let α := A/d+l
  let γ := (A*h^2+B*h+C)/d
  let δ := (2*A*h+B)/d+l*h
  have ng : γ≠0 := div_ne_zero res hd
  let T (s : k) := if d*s+e≠0 then ψ ((A*s^2+B*s+C)/(d*s+e)+l*s) else 0
  have away (s : k) : d*s+e≠0 ↔ s-h≠0 := by
    have eq : d*(s-h)=d*s+e := by dsimp [h]; field_simp; ring
    rw [←eq,mul_ne_zero_iff]
    simp [hd]
  have exactSum : (∑ s,T s)=kloostermanSum ψ α γ*ψ δ := by
    rw [kloostermanSum,Finset.sum_mul]
    rw [←Equiv.sum_comp (Equiv.subRight h) (fun t : k ↦ (if t=0 then 0 else ψ (α*t+γ/t))*ψ δ)]
    apply Finset.sum_congr rfl
    intro s _
    change T s=(if s-h=0 then 0 else ψ (α*(s-h)+γ/(s-h)))*ψ δ
    by_cases openRay : d*s+e≠0
    · rw [show T s=_ from ite_eq_left openRay,ite_eq_right ((away s).mp openRay),←AddChar.map_add_eq_mul]
      exact congrArg ψ (binaryPencil_rayDivision A B C d e l s hd openRay)
    · have shut := not_not.mp (fun hn ↦ openRay ((away s).mpr hn))
      simp [T,openRay,shut]
  have complete : ‖∑ s,T s‖≤2*Real.sqrt (residueSize k) := by
    rw [exactSum,norm_mul,AddChar.norm_apply,mul_one]
    simpa only [pow_zero,one_mul,kloostermanSum] using
      ((quadraticAndScalarSums_proved k ψ nt odd).2 α γ 0).1 (Or.inr (Or.inl ng))
  let S (s : k) := if d*s+e≠0 ∧ s∉deleted then ψ ((A*s^2+B*s+C)/(d*s+e)+l*s) else 0
  have err : ‖(∑ s,S s)-∑ s,T s‖≤deleted.card := by
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ s : k, if s∈deleted then (1:ℝ) else 0 := Finset.sum_le_sum (fun s _ ↦ by
        by_cases mem : s∈deleted <;> by_cases op : d*s+e=0 <;> simp [S,T,mem,op,AddChar.norm_apply])
      _ = _ := by simp
  exact (show ‖∑ s,S s‖≤‖∑ s,T s‖+‖(∑ s,S s)-∑ s,T s‖ by
    simpa only [add_sub_cancel] using norm_add_le (∑ s,T s) ((∑ s,S s)-∑ s,T s)).trans
    (add_le_add complete err)

end DimensionGrowth
