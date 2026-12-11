/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalPhase
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariateCubicWeil
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! The two pieces of the square-centre fibre when the five-coordinate
frequency is proportional to the displaced quadratic value. One piece is
linear in the free scalar; on the other the third coordinate has a cubic
phase with nonzero leading coefficient whenever the residual cube survives. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def squareBoundaryScalar (μ s r : k) : k := -(μ+r*(s+1)^2)/s^2

def squareBoundaryOpen (μ s r : k) : Prop :=
  s≠0 ∧ s+1≠0 ∧ r≠0 ∧ μ+r*(s+1)^2≠0 ∧ μ+r*(2*s+1)≠0

def squareInteriorOpen (μ s y : k) : Prop := μ≠0 ∧ s≠0 ∧ s+1≠0 ∧ y≠0

private theorem squareBoundary_phase (s a μ r κ m d : k) (_ns : s≠0) :
    r*(s+1)^2*m+s*d+κ*(squareBoundaryScalar μ s r*(a*s)^3+r*(a*(s+1))^3)=
      r*(s+1)^2*(m+κ*a^3)+s*(d-μ*κ*a^3) := by
  unfold squareBoundaryScalar
  field_simp
  ring

private theorem squareInterior_phase (s y a μ κ m d e : k) (ns : s≠0) (nt : s+1≠0) (ny : y≠0) :
    squareCentrePhase a μ 0 κ m d e s y=
      (κ*μ/(s*(s+1)))*y^3+(e-3*κ*μ*a^2)*y+(d-2*κ*μ*a^3)*s-μ*m-κ*μ*a^3 := by
  unfold squareCentrePhase squareCentreLeftScalar squareCentreRightScalar
  field_simp
  ring

private theorem maskedCharacterDifference [Fintype k] (ψ : AddChar k ℂ) (P : k → Prop) [DecidablePred P]
    (g : k → k) (V : Finset k) (outside : ∀ r,r∉V → P r) :
    ‖(∑ r : k,if P r then ψ (g r) else 0)-∑ r : k,ψ (g r)‖≤(V.card:ℝ) := by
  rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ r : k,if r∈V then (1:ℝ) else 0 := Finset.sum_le_sum fun r _ ↦ by
      by_cases inc : r∈V
      · split_ifs <;> simp_all [AddChar.norm_apply]
      · simp [inc,outside r inc]
    _ = _ := by simp

/-- The plane piece over the aligned centres y=0 costs O(q) unless both
coefficients vanish. The singular scalar equation at 2s+1=0 is included. -/
theorem fiveTernary_proportional_boundarySum [Fintype k] [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (μ A B : k) (active : A≠0 ∨ B≠0) :
    ‖∑ s : k,∑ r : k,if squareBoundaryOpen μ s r then ψ (r*(s+1)^2*A+s*B) else 0‖≤7*residueSize k := by
  let q : ℝ := Fintype.card k
  let f (s r : k) := r*(s+1)^2*A+s*B
  let S (s : k) := ∑ r : k,if squareBoundaryOpen μ s r then ψ (f s r) else 0
  let T (s : k) := ∑ r : k,ψ (f s r)
  let D : Finset k := {0,-1,-1/2}
  have cap : D.card≤3 := Finset.card_le_three
  have diff (s : k) : ‖S s-T s‖ ≤ (if s∈D then q else 3) := by
    by_cases rare : s∈D
    · rw [ite_eq_left rare]
      simpa [q,S,T] using maskedCharacterDifference ψ (squareBoundaryOpen μ s) (f s) Finset.univ (by simp)
    rw [ite_eq_right rare]
    have ns : s≠0 ∧ s≠ -1 ∧ s≠ -1/2 := by simpa [D] using rare
    have nt' : s+1≠0 := fun eq ↦ ns.2.1 (eq_neg_of_add_eq_zero_left eq)
    have nm : 2*s+1≠0 := fun eq ↦ ns.2.2 ((eq_div_iff (NeZero.ne (2:k))).mpr (by linear_combination eq))
    let V : Finset k := {0,-μ/(s+1)^2,-μ/(2*s+1)}
    have nc : V.card≤3 := Finset.card_le_three
    apply (maskedCharacterDifference ψ _ (f s) V ?_).trans (Nat.cast_le.mpr nc)
    intro r off
    have nr : r≠0 ∧ r≠ -μ/(s+1)^2 ∧ r≠ -μ/(2*s+1) := by simpa [V] using off
    exact ⟨ns.1,nt',nr.1,fun van ↦ nr.2.1 ((eq_div_iff (pow_ne_zero 2 nt')).mpr (by linear_combination van)),
      fun van ↦ nr.2.2 ((eq_div_iff nm).mpr (by linear_combination van))⟩
  have err : ‖(∑ s,S s)-∑ s,T s‖≤6*q := by
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans ((Finset.sum_le_sum fun s _ ↦ diff s).trans ?_)
    calc
      _ ≤ ∑ s : k,((if s∈D then q else 0)+3) := Finset.sum_le_sum fun s _ ↦ by by_cases h : s∈D <;> simp [h]
      _ = D.card*q+3*q := by simp [Finset.sum_add_distrib,q];ring
      _ ≤ 3*q+3*q := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast cap : (D.card:ℝ)≤3) (show 0≤q by positivity)) le_rfl
      _ = 6*q := by ring
  have ortho (s : k) : T s=(if (s+1)^2*A=0 then (Fintype.card k:ℂ) else 0)*ψ (s*B) := by
    have form (r : k) : f s r=((s+1)^2*A)*r+s*B := by dsimp [f];ring
    simp only [T,form,AddChar.map_add_eq_mul,←Finset.sum_mul,sum_char_mul ψ nt]
  have full : ‖∑ s,T s‖≤q := by
    by_cases nz : A≠0
    · have uniq (s : k) : (s+1)^2*A=0 ↔ s= -1 := by simp [nz,add_eq_zero_iff_eq_neg]
      simp_rw [ortho,uniq]
      simp [ite_mul,q,AddChar.norm_apply]
    obtain ne := active.resolve_left nz
    simp_rw [ortho,not_not.mp nz,mul_zero,ite_true,←Finset.mul_sum]
    simp only [mul_comm _ B,sum_char_mul ψ nt,ite_eq_right ne,mul_zero,norm_zero]
    positivity
  change ‖∑ s,S s‖≤7*q
  have triangle := norm_add_le ((∑ s,S s)-∑ s,T s) (∑ s,T s)
  rw [sub_add_cancel] at triangle
  linarith

/-- For a nonzero cubic coefficient the second piece costs q(1+2√q),
including y=0 omitted on every contributing fibre. -/
theorem fiveTernary_proportional_interiorCubicSum [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (p3 : ringChar k≠3) (μ A D E c : k) (nonzero : A≠0) :
    ‖∑ s : k,∑ y : k,if squareInteriorOpen μ s y then ψ ((A/(s*(s+1)))*y^3+E*y+D*s+c) else 0‖
      ≤ residueSize k*(1+2*Real.sqrt (residueSize k)) := by
  let f (s y : k) := (A/(s*(s+1)))*y^3+E*y+D*s+c
  have each (s : k) : ‖∑ y : k,if squareInteriorOpen μ s y then ψ (f s y) else 0‖≤1+2*Real.sqrt (residueSize k) := by
    by_cases valid : μ≠0 ∧ s≠0 ∧ s+1≠0
    swap
    · have no (y : k) : ¬squareInteriorOpen μ s y := fun h ↦ valid ⟨h.1,h.2.1,h.2.2.1⟩
      simp only [no,ite_false,Finset.sum_const_zero,norm_zero];positivity
    have difference := maskedCharacterDifference ψ (squareInteriorOpen μ s) (f s) {0} (fun y hy ↦ ⟨valid.1,valid.2.1,valid.2.2,by simpa using hy⟩)
    have bound := cubicCharacterSum_bound ψ nt p3 (A/(s*(s+1))) 0 E (D*s+c) (div_ne_zero nonzero (mul_ne_zero valid.2.1 valid.2.2))
    have form (y : k) : f s y=cubicValue (A/(s*(s+1))) 0 E (D*s+c) y := by dsimp [f,cubicValue];ring
    have complete : ‖∑ y : k,ψ (f s y)‖≤2*Real.sqrt (residueSize k) := by simpa only [form,cubicCharacterSum] using bound
    have tri := norm_add_le ((∑ y : k,if squareInteriorOpen μ s y then ψ (f s y) else 0)-∑ y : k,ψ (f s y)) (∑ y : k,ψ (f s y))
    rw [sub_add_cancel] at tri
    simpa only [Finset.card_singleton,Nat.cast_one] using tri.trans (add_le_add difference complete)
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun s _ ↦ each s).trans_eq (by simp [residueSize,mul_add]))

/-- With no residual cube the interior trace factors into two punctured
linear sums. Two independent linear frequency equations are necessary for
the full q² size. -/
theorem fiveTernary_proportional_interiorLinearSum [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (μ D E c : k) (active : D≠0 ∨ E≠0) :
    ‖∑ s : k,∑ y : k,if squareInteriorOpen μ s y then ψ (D*s+E*y+c) else 0‖≤2*residueSize k := by
  by_cases silent : μ=0
  · simp [squareInteriorOpen,silent,residueSize]
  let S := ∑ s : k,if s≠0 ∧ s+1≠0 then ψ (D*s) else 0
  let Y := ∑ y : k,if y≠0 then ψ (E*y) else 0
  have split : (∑ s : k,∑ y : k,if squareInteriorOpen μ s y then ψ (D*s+E*y+c) else 0)=S*Y*ψ c := by
    simp only [S,Y,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hs : s≠0 ∧ s+1≠0 <;> by_cases hy : y≠0 <;>
      simp_all [squareInteriorOpen,AddChar.map_add_eq_mul]
  have trivialBound (g : k → ℂ) (cap : ∀ y,‖g y‖≤1) : ‖∑ y,g y‖≤residueSize k :=
    (norm_sum_le ..).trans ((Finset.sum_le_sum (fun y _ ↦ cap y)).trans_eq (by simp [residueSize]))
  rw [split,norm_mul,norm_mul,AddChar.norm_apply,mul_one]
  rcases active with a|b
  · have ds := maskedCharacterDifference ψ (fun s : k ↦ s≠0 ∧ s+1≠0) (fun s ↦ D*s) {0,-1}
      (fun s hs ↦ ⟨fun h ↦ hs (by simp [h]),fun h ↦ hs (by simp [eq_neg_of_add_eq_zero_left h])⟩)
    rw [sum_char_mul ψ nt,ite_eq_right a,sub_zero] at ds
    have cap : ({0,-1}:Finset k).card≤2 := Finset.card_le_two
    have sc : ‖S‖≤2 := by simpa [S] using ds.trans (Nat.cast_le.mpr cap)
    exact mul_le_mul sc (trivialBound _ (fun y ↦ by split_ifs <;> simp [AddChar.norm_apply])) (norm_nonneg _) (by norm_num)
  · have ds := maskedCharacterDifference ψ (fun y : k ↦ y≠0) (fun y ↦ E*y) {0} (by simp)
    rw [sum_char_mul ψ nt,ite_eq_right b,sub_zero,Finset.card_singleton,Nat.cast_one] at ds
    have sc : ‖S‖≤residueSize k := trivialBound _ (fun s ↦ by split_ifs <;> simp [AddChar.norm_apply])
    have yc : ‖Y‖≤1 := by simpa [Y] using ds
    calc
      ‖S‖*‖Y‖ ≤ residueSize k*1 := mul_le_mul sc yc (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_one,two_mul];exact le_add_of_nonneg_right (Nat.cast_nonneg _)

end DimensionGrowth
