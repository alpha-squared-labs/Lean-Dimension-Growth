/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointRationalDirections
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The free dilation parameter in the exceptional four-output model.
Summing over all nonzero ground-field dilations reduces the cubic phase
to a count of the roots of one ternary cubic. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

private theorem ternaryCubic_rootCount (P : Poly k 3) (ne : P ≠ 0) (degree : P.totalDegree ≤ 3) :
    ((Finset.univ : Finset (Vec k 3)).filter (fun x ↦ eval x P = 0)).card ≤ 3*(Fintype.card k)^2 := by
  let q := Fintype.card k
  have pos : 0 < q := Fintype.card_pos
  let N := ((Finset.univ : Finset (Vec k 3)).filter (fun x ↦ eval x P = 0)).card
  have z := schwartz_zippel_totalDegree ne (Finset.univ : Finset k)
  have grid : Fintype.piFinset (fun _ : Fin 3 ↦ (Finset.univ : Finset k)) = Finset.univ := by ext; simp
  rw [grid,Finset.card_univ] at z
  have qp : 0 < (q : ℚ≥0) := by exact_mod_cast pos
  have zN : N*q ≤ P.totalDegree*q^3 := by exact_mod_cast (div_le_div_iff₀ (pow_pos qp _) qp).mp z
  change N ≤ 3*q^2
  apply le_of_mul_le_mul_right ?_ pos
  exact (zN.trans (Nat.mul_le_mul_right _ degree)).trans_eq (by ring)

/-- A bounded ternary cubic and any unit-modulus twist independent of
the dilation give at most four times the three-dimensional grid. -/
theorem endpointRadialCubic_sum (P : Poly k 3) (ne : P ≠ 0) (degree : P.totalDegree ≤ 3)
    (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (W : Vec k 3 → ℂ) (unit : ∀ x, ‖W x‖ ≤ 1) :
    ‖∑ x : Vec k 3, W x * ∑ r ∈ (Finset.univ : Finset k).erase 0, ψ (r*eval x P)‖ ≤
      4*(Fintype.card k:ℝ)^3 := by
  classical
  let q := Fintype.card k
  let Z := (Finset.univ : Finset (Vec k 3)).filter (fun x ↦ eval x P = 0)
  have roots : (Z.card:ℝ) ≤ 3*(q:ℝ)^2 := by exact_mod_cast ternaryCubic_rootCount P ne degree
  have orth (c : k) : ∑ r ∈ (Finset.univ : Finset k).erase 0, ψ (r*c) =
      (if c = 0 then (q:ℂ) else 0)-1 := by
    have all : ∑ r : k, ψ (r*c) = if c = 0 then (q:ℂ) else 0 := by
      simpa only [q,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift c (AddChar.IsPrimitive.of_ne_one nontriv)
    have a := (Finset.univ.sum_erase_add (fun r : k ↦ ψ (r*c)) (Finset.mem_univ 0)).trans all
    simpa using eq_sub_of_add_eq a
  have localBound (x : Vec k 3) : ‖W x * ∑ r ∈ (Finset.univ : Finset k).erase 0, ψ (r*eval x P)‖ ≤
      (if eval x P = 0 then (q:ℝ) else 0)+1 := by
    rw [orth,norm_mul]
    apply (mul_le_mul_of_nonneg_right (unit x) (norm_nonneg _)).trans
    rw [one_mul]
    exact (norm_sub_le ..).trans_eq (by split_ifs <;> simp)
  calc
    _ ≤ ∑ x : Vec k 3, ‖W x * ∑ r ∈ (Finset.univ : Finset k).erase 0, ψ (r*eval x P)‖ := norm_sum_le ..
    _ ≤ ∑ x : Vec k 3, ((if eval x P = 0 then (q:ℝ) else 0)+1) := Finset.sum_le_sum fun x _ ↦ localBound x
    _ = (Z.card:ℝ)*q+(q:ℝ)^3 := by
      rw [Finset.sum_add_distrib,←Finset.sum_filter]
      simp [Z,q,Fintype.card_pi,nsmul_eq_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right roots (Nat.cast_nonneg q : (0:ℝ) ≤ q)]

omit [Fintype k] [DecidableEq k] in
/-- The cubic used in a radial Fourier sum stays nonzero after every
nonzero scalar multiple, linear frequency and constant twist. -/
theorem endpointTernarySlice_polynomial (G : Poly k (3+2)) (hom : G.IsHomogeneous 3)
    (top : freezeTrailing (m := 3) (0 : Vec k 2) G ≠ 0) (b : k) (nb : b ≠ 0)
    (z : Vec k 2) (l : Vec k 3) (c : k) :
    ∃ P : Poly k 3, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
      ∀ y, eval y P = b*eval (Fin.append y z) G + dot l y+c := by
  let A := freezeTrailing z G
  let B := linForm l + C c
  have deg : A.totalDegree = 3 := (cubicSlice_atInfinity G hom top z).1
  have low : B.totalDegree ≤ 1 := (totalDegree_add ..).trans (max_le
    ((IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (l i) i).totalDegree_le) (by simp))
  let P := C b*A + B
  have degree : P.totalDegree = 3 := by
    have nz : A ≠ 0 := fun h ↦ by simp [h] at deg
    have mul : (C b*A).totalDegree = 3 := by rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr nb) nz,totalDegree_C,zero_add,deg]
    exact (totalDegree_add_eq_left_of_totalDegree_lt (by omega : B.totalDegree < (C b*A).totalDegree)).trans mul
  refine ⟨P,fun eq ↦ by simp [eq] at degree,degree.le,fun y ↦ ?_⟩
  simp only [P,A,B,map_add,map_mul,eval_C,eval_freezeTrailing G y z]
  simp [linForm,dot,add_assoc]

end DimensionGrowth
