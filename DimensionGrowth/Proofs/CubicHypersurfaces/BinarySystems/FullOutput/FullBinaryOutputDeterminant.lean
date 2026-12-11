/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagBorder
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! Three independent binary outputs on a codimension-three span.
The determinant in the three output coordinates is computed before any
choice of a local Grassmann chart. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

/-- Coordinates of a symmetric binary bilinear form, in the order
(00, 01, 11). -/
def binarySymmetricEntries {k : Type} (t : Vec k 3) : Mat k 2 :=
  !![t 0,t 1;t 1,t 2]

/-- The action of a change of the two arguments on the three
independent entries of a symmetric matrix. -/
def binarySymmetricChange {k : Type} [CommRing k] (T : Mat k 2) : Mat k 3 :=
  !![(T 0 0)^2, 2*T 0 0*T 1 0, (T 1 0)^2;
     T 0 0*T 0 1, T 0 0*T 1 1+T 1 0*T 0 1, T 1 0*T 1 1;
     (T 0 1)^2, 2*T 0 1*T 1 1, (T 1 1)^2]

theorem binarySymmetricChange_det {k : Type} [CommRing k] (T : Mat k 2) :
    (binarySymmetricChange T).det=T.det^3 := by
  simp [binarySymmetricChange,Matrix.det_fin_three,Matrix.det_fin_two]
  ring

/-- Evaluate the (00,01,11) tensor entries on a chosen pair of vectors,
including arbitrary dependent pairs. -/
theorem binarySymmetricChange_apply {k : Type} [CommRing k] (T : Mat k 2) (t : Vec k 3) :
    binarySymmetricChange T *ᵥ t =
      ![T.col 0 ⬝ᵥ binarySymmetricEntries t *ᵥ T.col 0,
        T.col 0 ⬝ᵥ binarySymmetricEntries t *ᵥ T.col 1,
        T.col 1 ⬝ᵥ binarySymmetricEntries t *ᵥ T.col 1] := by
  ext i
  fin_cases i <;> simp [binarySymmetricChange,binarySymmetricEntries,Matrix.mulVec,Matrix.col,
    dotProduct,Fin.sum_univ_three,Fin.sum_univ_two] <;> ring

/-- Appending linear functionals to independent defining rows only
uses their values on the common kernel. A change of these restrictions
by Z multiplies every full minor by det Z. -/
theorem rowMinor_restrictedRows {k α β ν : Type} [Field k] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν]
    (W : Matrix α ν k) (sur : Function.Surjective W.mulVec)
    (D U : Matrix β ν k) (Z : Matrix β β k)
    (value : ∀ v, W *ᵥ v=0 → D *ᵥ v=Z *ᵥ (U *ᵥ v)) (d : α ⊕ β → ν) :
    rowMinor (fromRows W D) d = Z.det * rowMinor (fromRows W U) d := by
  obtain ⟨I,right⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp sur
  let N := 1-I*W
  have zero : W*N=0 := by simp [N,Matrix.mul_sub,← Matrix.mul_assoc,right]
  have vanish : (D-Z*U)*N=0 := by
    ext i j
    have kernel : W *ᵥ N.col j=0 := by rw [← col_mul_eq_mulVec_col,zero]; rfl
    change ((D-Z*U) *ᵥ N.col j) i=0
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,value _ kernel,sub_self]
    rfl
  let Y := (D-Z*U)*I
  have eq : D=Y*W+Z*U := by
    rw [show N=1-I*W from rfl,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc] at vanish
    exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp vanish))
  have rows : fromRows W D = (fromBlocks 1 0 Y Z)*fromRows W U := by
    rw [fromBlocks_mul_fromRows]; simp only [Matrix.one_mul,Matrix.zero_mul,add_zero,← eq]
  rw [rows,rowMinor_mul_left,det_fromBlocks_zero₁₂,det_one,one_mul]

/-- Three output functionals on the geometric span and two quotient
coordinates on the hyperplane. The full section vertex will be recovered
as their common kernel. -/
def fullBinaryOutput {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (E S H : Submodule k (Vec k n)) : Prop :=
  E ≤ S ∧ S ≤ H ∧ finrank k H+1=n ∧
  ∃ (L : H →ₗ[k] Vec k 2) (u : S →ₗ[k] Vec k 3),
    Function.Surjective L ∧ Function.Surjective u ∧
    (∀ x : H, L x=0 ↔ x.val ∈ S) ∧ (∀ s : S, u s=0 ↔ s.val ∈ E) ∧
    ∀ (s : S) (x y : H), x.val ⬝ᵥ hessian F s.val *ᵥ y.val =
      L x ⬝ᵥ binarySymmetricEntries (u s) *ᵥ L y

/-- The original Hessian rows obtained by testing two vectors of the
hyperplane. Evaluations on the radical use the same pair of lifts in all
three output coordinates. -/
def binaryHessianRows {k : Type} [Field k] {n : ℕ} (F : Poly k n) (X : Fin 2 → Vec k n) :
    Matrix (Fin 3) (Fin n) k :=
  Matrix.of ![hessian F (X 0) *ᵥ X 0, hessian F (X 0) *ᵥ X 1, hessian F (X 1) *ᵥ X 1]

theorem fullBinaryOutput_originalMinor {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3)
    (a : Vec k n) (B : Matrix (Fin 2) (Fin n) k) (U : Matrix (Fin 3) (Fin n) k)
    (sur : Function.Surjective (prependFlagRow a B).mulVec)
    (values : ∀ v, prependFlagRow a B *ᵥ v=0 → ∀ x y, a ⬝ᵥ x=0 → a ⬝ᵥ y=0 →
      x ⬝ᵥ hessian F v *ᵥ y = (B *ᵥ x) ⬝ᵥ binarySymmetricEntries (U *ᵥ v) *ᵥ (B *ᵥ y))
    (X : Fin 2 → Vec k n) (tangent : ∀ i, a ⬝ᵥ X i=0) (d : Fin 3 ⊕ Fin 3 → Fin n) :
    let W := prependFlagRow a B
    let T := (Matrix.of fun i ↦ B *ᵥ X i)ᵀ
    rowMinor (fromRows W (binaryHessianRows F X)) d = T.det^3 * rowMinor (fromRows W U) d := by
  intro W T
  rw [← binarySymmetricChange_det]
  apply rowMinor_restrictedRows _ sur
  intro v kernel
  rw [binarySymmetricChange_apply]
  have row (i j : Fin 2) : (hessian F (X i) *ᵥ X j) ⬝ᵥ v =
      T.col i ⬝ᵥ binarySymmetricEntries (U *ᵥ v) *ᵥ T.col j :=
    (dotProduct_comm ..).trans ((cubicHessian_triple_swap hom (X i) v (X j)).trans
      (values v kernel _ _ (tangent i) (tangent j)))
  ext i
  fin_cases i
  · exact row 0 0
  · exact row 0 1
  · exact row 1 1

end DimensionGrowth
