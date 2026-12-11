/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! The count for large regular binary pencils inequalities for each actual scalar-fibre stratum. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Pencil

def singularRow (m r d : ℕ) (twist : Bool) (i : Fin 4) : ℝ × ℕ :=
  let e := (m:ℝ)-(r:ℝ)/2
  let j := 2*(m-d)
  ![(0,0), (if twist then e-1 else if Odd r then e-1/2 else e,m-(d+1)),
    (if twist then e else e+1/2,j),(if twist then e else if Odd r then e+1/2 else e+1,j+1)] i

theorem singularRow_budget {m r d : ℕ} (hm : 7≤m) (hr : 3≤r) (size : d+1≤m)
    (twist : Bool) (dim : d=if twist then r+1 else r) (i : Fin 4) :
    6*(singularRow m r d twist i).1-(singularRow m r d twist i).2≤5*((m+2:ℕ):ℝ)-16 ∧
    (singularRow m r d twist i).2≤(m+2)+(m+2) := by
  have sm : (7:ℝ)≤m := by exact_mod_cast hm
  have sr : (3:ℝ)≤r := by exact_mod_cast hr
  have ord : d≤m := by omega
  have evenMin (no : ¬Odd r) : (4:ℝ)≤r := by
    have : r≠3 := fun eq ↦ no (eq ▸ (by decide : Odd 3))
    exact_mod_cast (show 4≤r by omega)
  cases twist <;> simp only [Bool.false_eq_true,ite_false,ite_true] at dim <;> subst d
  all_goals fin_cases i
  all_goals by_cases parity : Odd r
  all_goals try have four := evenMin parity
  all_goals constructor
  all_goals simp [singularRow,parity,Nat.cast_sub size,Nat.cast_sub ord]
  all_goals first | omega | linarith only [sm,sr,four] | linarith only [sm,sr]

/-- Convert the analytic square-root and one-scalar estimates to the real
powers in the row table, with a single coefficient depending only on m. -/
theorem singularRow_powerBounds (m : ℕ) (Q e : ℝ) (q1 : 1≤Q) :
    let G := Q^e
    let C := 2*(m:ℝ)+11
    2*G/Q≤C*Q^(e-1) ∧ G*((2*m+6:ℕ)+3*Real.sqrt Q)/Q≤C*Q^(e-1/2) ∧
    2*G≤C*Q^e ∧ G≤C*Q^e ∧ G*((2*m+8:ℕ)+3*Real.sqrt Q)≤C*Q^(e+1/2) ∧
    Q*G≤C*Q^(e+1) := by
  intro G C
  have pos : 0<Q := by linarith
  have mc : 0≤(m:ℝ) := Nat.cast_nonneg _
  have nG : 0≤G := Real.rpow_nonneg pos.le _
  have sq := Real.one_le_sqrt.mpr q1
  have co (a : ℕ) (ha : a≤8) : ((2*m+a:ℕ):ℝ)+3*Real.sqrt Q≤C*Real.sqrt Q := by
    have small : (a:ℝ)≤8 := by exact_mod_cast ha
    dsimp [C]; push_cast
    nlinarith [mul_nonneg mc (sub_nonneg.mpr sq)]
  have low : 2*G≤C*Q^e := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) nG
  have save (a : ℕ) (ha : a≤8) : G*((2*m+a:ℕ)+3*Real.sqrt Q)≤C*Q^(e+1/2) := by
    rw [Real.rpow_add pos,←Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left (co a ha) nG).trans_eq (by dsimp [G]; ring)
  refine ⟨?_,?_,low,le_mul_of_one_le_left nG (by dsimp [C]; linarith),save 8 le_rfl,?_⟩
  · rw [Real.rpow_sub pos,Real.rpow_one,mul_div_assoc']
    exact div_le_div_of_nonneg_right low pos.le
  · rw [show e-1/2=e+1/2-1 by ring,Real.rpow_sub pos,Real.rpow_one,mul_div_assoc']
    exact div_le_div_of_nonneg_right (save 6 (by decide)) pos.le
  · rw [Real.rpow_add pos,Real.rpow_one,mul_comm Q]
    exact le_mul_of_one_le_left (mul_nonneg nG pos.le) (by dsimp [C]; linarith)

end DimensionGrowth.Pencil
