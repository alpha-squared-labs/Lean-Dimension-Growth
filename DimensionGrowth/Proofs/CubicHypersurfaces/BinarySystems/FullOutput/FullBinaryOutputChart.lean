/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputDeterminant
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagLocal

/-! Local coordinate charts for the three independent binary outputs.
At a finite place all local constants below can be chosen equal to one. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Coordinate representatives in the hyperplane normalized at p. -/
def binaryChartDirection (a : Vec k n) (p i : Fin n) : Vec k n :=
  Pi.single i 1 - (a i/a p) • Pi.single p 1

theorem binaryChartDirection_tangent (a : Vec k n) (p i : Fin n) (nonzero : a p≠0) :
    a ⬝ᵥ binaryChartDirection a p i=0 := by
  rw [binaryChartDirection,dotProduct_sub,dotProduct_smul,dotProduct_single_one,dotProduct_single_one,smul_eq_mul]
  field_simp
  ring

def binaryChartMatrix (a : Vec k n) (B : Matrix (Fin 2) (Fin n) k) (p : Fin n)
    (i : Fin 2 → Fin n) : Mat k 2 :=
  (Matrix.of fun j : Fin 2 ↦ B *ᵥ binaryChartDirection a p (i j))ᵀ

theorem binaryChartMatrix_entry (a : Vec k n) (B : Matrix (Fin 2) (Fin n) k) (p : Fin n)
    (i : Fin 2 → Fin n) (r j : Fin 2) :
    binaryChartMatrix a B p i r j=B r (i j)-(a (i j)/a p)*B r p := by
  simp [binaryChartMatrix,binaryChartDirection,mulVec_sub,mulVec_smul]

/-- Expansion of the original three-row minor by its normal row after
subtracting multiples of that row from both quotient coordinates. -/
theorem binaryChart_minorExpansion (a : Vec k n) (B : Matrix (Fin 2) (Fin n) k) (p : Fin n)
    (j : Fin 3 → Fin n) :
    rowMinor (prependFlagRow a B) j =
      a (j 0)*(binaryChartMatrix a B p ![j 1,j 2]).det -
      a (j 1)*(binaryChartMatrix a B p ![j 0,j 2]).det +
      a (j 2)*(binaryChartMatrix a B p ![j 0,j 1]).det := by
  have first (i : Fin n) : prependFlagRow a B 0 i=a i := rfl
  have second (i : Fin n) : prependFlagRow a B 1 i=B 0 i := rfl
  have last (i : Fin n) : prependFlagRow a B 2 i=B 1 i := rfl
  simp [rowMinor,Matrix.det_fin_three,Matrix.det_fin_two,binaryChartMatrix_entry,div_eq_mul_inv,first,second,last]
  ring

/-- A sum of at most c terms in the archimedean norm and any finite
number of terms in an ultrametric norm. -/
theorem binaryChart_sumBound {ι : Type} [Fintype ι] [Nonempty ι] (v : AbsoluteValue k ℝ)
    {c : ℝ} (hc : 1 ≤ c) (cost : IsNonarchimedean v ∨ (Fintype.card ι:ℝ) ≤ c)
    (f : ι → k) {T : ℝ} (bound : ∀ i, v (f i) ≤ T) : v (∑ i, f i) ≤ c*T := by
  have ht : 0 ≤ T := (v.nonneg _).trans (bound (Classical.arbitrary ι))
  rcases cost with na | card
  · exact (na.apply_sum_univ_le.trans (ciSup_le bound)).trans (le_mul_of_one_le_left ht hc)
  · exact (v.sum_le _ _).trans ((Finset.sum_le_sum (fun i _ ↦ bound i)).trans
      (by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using mul_le_mul_of_nonneg_right card ht))

theorem binaryChart_subBound (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c)
    (cost : IsNonarchimedean v ∨ 2 ≤ c) (x y : k) {T : ℝ} (hx : v x ≤ T) (hy : v y ≤ T) :
    v (x-y) ≤ c*T := by
  have sum := binaryChart_sumBound (ι:=Fin 2) v hc (by simpa using cost) ![x,-y]
    (T:=T) (fun i ↦ Fin.cases hx (fun j ↦ by fin_cases j; simpa using hy) i)
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,sub_eq_add_neg] using sum

/-- The largest restricted binary minor controls every original triple
minor of the span. This comparison permits different maximal charts for
the hyperplane and for the span. -/
theorem binaryChart_controlsSpan (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c)
    (cost : IsNonarchimedean v ∨ 3 ≤ c) (a : Vec k n) (B : Matrix (Fin 2) (Fin n) k)
    (p : Fin n) {A J : ℝ} (capA : ∀ i, v (a i) ≤ A)
    (capJ : ∀ i, v (binaryChartMatrix a B p i).det ≤ J) (j : Fin 3 → Fin n) :
    v (rowMinor (prependFlagRow a B) j) ≤ c*(A*J) := by
  let q (l t : Fin 3) := (binaryChartMatrix a B p ![j l,j t]).det
  have term (i l t : Fin 3) : v (a (j i)*q l t) ≤ A*J := by
    rw [map_mul]
    exact mul_le_mul (capA _) (capJ _) (v.nonneg _) ((v.nonneg _).trans (capA p))
  let f : Fin 3 → k := ![a (j 0)*q 1 2,-(a (j 1)*q 0 2),a (j 2)*q 0 1]
  have bound : ∀ i, v (f i) ≤ A*J := by
    intro i
    fin_cases i
    · exact term 0 1 2
    · change v (-(a (j 1)*q 0 2)) ≤ _
      simpa using (term 1 0 2)
    · exact term 2 0 1
  have sum := binaryChart_sumBound v hc (by simpa using cost) f bound
  rw [binaryChart_minorExpansion a B p j]
  simpa [Fin.sum_univ_three,f,q,sub_eq_add_neg,add_assoc] using sum

/-- A derivative tested on two chart lifts has two successive
differences, so costs one at a finite place, and two subtraction constants
at an infinite place. -/
theorem binaryChart_hessianBound [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c) (cost : IsNonarchimedean v ∨ 2 ≤ c)
    (a : Vec k n) (p : Fin n) (ratios : ∀ i, v (a i/a p) ≤ 1)
    {T : ℝ} (tensor : ∀ i j l, v (hessian F (Pi.single i 1) j l) ≤ T) (r s t : Fin n) :
    v ((hessian F (binaryChartDirection a p r) *ᵥ binaryChartDirection a p s) t) ≤ c*(c*T) := by
  let M (i : Fin n) := hessian F (Pi.single i 1)
  let h (i : Fin n) := a i/a p
  have scale (i) (z : k) {C : ℝ} (hz : v z ≤ C) : v (h i*z) ≤ C := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (ratios i) (v.nonneg _)).trans ((one_mul _).le.trans hz)
  have one (i j l) : v (M i j l-h r*M p j l) ≤ c*T :=
    binaryChart_subBound v hc cost _ _ (tensor ..) (scale r _ (tensor ..))
  rw [binaryChartDirection,← cubicHessianMap_apply hom,map_sub,map_smul,
    cubicHessianMap_apply hom,cubicHessianMap_apply hom,binaryChartDirection,mulVec_sub,mulVec_smul,
    mulVec_single_one,mulVec_single_one]
  exact binaryChart_subBound v hc cost _ _ (one r t s) (scale s _ (one r t p))

end DimensionGrowth
