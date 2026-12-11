/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputDeterminant

/-! Laplace expansion lifts each four-column Plücker coordinate to an
actual vector in the three-row kernel. Evaluating its restricted Hessian
on any three original columns gives the same bordered determinant. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- A cofactor relation supported on one more column than there are rows, including
column choices with repetitions. -/
def binaryOutputLift {r : ℕ} (p : (Fin r → Fin n) → k) (c : Fin (r+1) → Fin n) : Vec k n :=
  ∑ j, ((-1:k)^j.val * p (c ∘ j.succAbove)) • Pi.single (c j) 1

theorem binaryOutputLift_dot {r : ℕ} (W : Matrix (Fin r) (Fin n) k) (c : Fin (r+1) → Fin n)
    (u : Vec k n) :
    u ⬝ᵥ binaryOutputLift (rowMinor W) c = rowMinor (prependFlagRow u W) c := by
  rw [binaryOutputLift,dotProduct_sum,rowMinor,Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [dotProduct_smul,dotProduct_single_one,smul_eq_mul]
  change _ = (-1:k)^j.val * u (c j) * rowMinor W (c ∘ j.succAbove)
  ring

theorem binaryOutputLift_in_kernel {r : ℕ} (W : Matrix (Fin r) (Fin n) k) (c : Fin (r+1) → Fin n) :
    W *ᵥ binaryOutputLift (rowMinor W) c = 0 := by
  funext j
  change W.row j ⬝ᵥ _ = 0
  rw [binaryOutputLift_dot]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j).symm rfl

/-- Place a small coordinate tuple on the selected original columns. -/
def binaryColumnMap {m : ℕ} (d : Fin m → Fin n) : Vec k m →ₗ[k] Vec k n :=
  Fintype.linearCombination k (fun i ↦ Pi.single (d i) 1)

theorem binaryColumnMap_dot {m : ℕ} (d : Fin m → Fin n) (b : Vec k n) (x : Vec k m) :
    b ⬝ᵥ binaryColumnMap d x = (b ∘ d) ⬝ᵥ x := by
  simp only [binaryColumnMap,Fintype.linearCombination_apply,dotProduct_sum,dotProduct_smul,dotProduct_single_one,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

theorem binaryColumnMap_mulVec {m r s : ℕ} (d : Fin m → Fin n) (f : Fin s → Fin r)
    (A : Matrix (Fin r) (Fin n) k) (x : Vec k m) :
    (A *ᵥ binaryColumnMap d x) ∘ f = A.submatrix f d *ᵥ x :=
  funext fun i ↦ binaryColumnMap_dot d (A.row (f i)) x

theorem binaryColumnMap_pair {m : ℕ} (d : Fin m → Fin n) (A : Mat k n) (x y : Vec k m) :
    binaryColumnMap d x ⬝ᵥ A *ᵥ binaryColumnMap d y = x ⬝ᵥ A.submatrix d d *ᵥ y := by
  rw [dotProduct_comm (binaryColumnMap d x),binaryColumnMap_dot,binaryColumnMap_mulVec,
    dotProduct_comm]

/-- The original blocked Hessian yields the product of squares of the
two complete Plücker arrays and the nonzero binary discriminant. -/
theorem binaryOutput_border_identity (a u : Vec k n) (B : Matrix (Fin 2) (Fin n) k)
    (Q : Mat k 2) (F : Poly k n)
    (restrict : ∀ v, prependFlagRow a B *ᵥ v = 0 → ∀ x y, a ⬝ᵥ x = 0 → a ⬝ᵥ y = 0 →
      x ⬝ᵥ hessian F v *ᵥ y = (2*(u ⬝ᵥ v))*((B *ᵥ x) ⬝ᵥ Q *ᵥ (B *ᵥ y)))
    (c : Fin 4 → Fin n) (d : Fin 3 → Fin n) :
    let W := prependFlagRow a B
    let v := binaryOutputLift (rowMinor W) c
    binaryBorder (a ∘ d) ((hessian F v).submatrix d d) =
      (4*Q.det) * (rowMinor (prependFlagRow u W) c)^2 * (rowMinor W d)^2 := by
  let W := prependFlagRow a B
  let v := binaryOutputLift (rowMinor W) c
  have h := restrict v (binaryOutputLift_in_kernel W c)
  have pair (x y : Vec k 3) (hx : (a ∘ d) ⬝ᵥ x = 0) (hy : (a ∘ d) ⬝ᵥ y = 0) :
      x ⬝ᵥ (hessian F v).submatrix d d *ᵥ y = (2*(u ⬝ᵥ v)) *
        ((B.submatrix id d *ᵥ x) ⬝ᵥ Q *ᵥ (B.submatrix id d *ᵥ y)) := by
    have eq := h (binaryColumnMap d x) (binaryColumnMap d y)
      ((binaryColumnMap_dot d a x).trans hx) ((binaryColumnMap_dot d a y).trans hy)
    rw [binaryColumnMap_pair,show B *ᵥ binaryColumnMap d x = _ from binaryColumnMap_mulVec d id B x,
      show B *ᵥ binaryColumnMap d y = _ from binaryColumnMap_mulVec d id B y] at eq
    exact eq
  have eq := binaryBorder_of_restriction _ _ _ _ _ pair
  have matrix : Matrix.of (Fin.cons (a ∘ d) (B.submatrix id d).row) = W.submatrix id d := by
    ext i j
    exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [matrix, show u ⬝ᵥ v = _ from binaryOutputLift_dot W c u] at eq
  change binaryBorder (a ∘ d) ((hessian F v).submatrix d d) = _
  rw [eq]
  change (2*_)^2 * Q.det * (rowMinor W d)^2 = _
  ring

end DimensionGrowth
