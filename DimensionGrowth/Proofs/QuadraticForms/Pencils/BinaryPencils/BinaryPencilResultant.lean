/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputDeterminant
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! The binary resultant of two quadratic outputs. Their middle
coefficients are the off-diagonal entries of symmetric matrices. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

def binaryOutputPairMinor {k : Type} [CommRing k] (Q : Matrix (Fin 3) (Fin 2) k)
    (i j : Fin 3) : k := (Q.submatrix ![i,j] id).det

/-- Resultant of the two binary quadratics aX²+2bXY+cY². -/
def binaryPencilResultant {k : Type} [CommRing k] (Q : Matrix (Fin 3) (Fin 2) k) : k :=
  (binaryOutputPairMinor Q 0 2)^2-4*binaryOutputPairMinor Q 0 1*binaryOutputPairMinor Q 1 2

theorem binaryOutputPairMinor_formula {k : Type} [CommRing k] (Q : Matrix (Fin 3) (Fin 2) k)
    (i j : Fin 3) : binaryOutputPairMinor Q i j=Q i 0*Q j 1-Q i 1*Q j 0 := by
  exact Matrix.det_fin_two _

set_option maxHeartbeats 450000 in
/-- A change of the two normal arguments has weight four on the
binary resultant. No inverse of the change matrix is used. -/
theorem binaryPencilResultant_change {k : Type} [CommRing k] (T : Mat k 2) (Q : Matrix (Fin 3) (Fin 2) k) :
    binaryPencilResultant (binarySymmetricChange T*Q)=T.det^4*binaryPencilResultant Q := by
  simp [binaryPencilResultant,binaryOutputPairMinor_formula,binarySymmetricChange,
    Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.det_fin_two]
  ring

/-- A common nonzero argument of both binary quadrics annihilates the
resultant. This implication also applies to forms over an extension. -/
theorem binaryPencilResultant_of_commonZero {k : Type} [Field k] (Q : Matrix (Fin 3) (Fin 2) k)
    (v : Vec k 2) (nz : v≠0)
    (zero : ∀ i, v ⬝ᵥ binarySymmetricEntries (Q.col i) *ᵥ v=0) : binaryPencilResultant Q=0 := by
  classical
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nz
  let w := if j=0 then (Pi.single 1 1 : Vec k 2) else Pi.single 0 1
  let T : Mat k 2 := (Matrix.of ![v,w])ᵀ
  have change (i : Fin 2) : (binarySymmetricChange T*Q) 0 i=0 := by
    have eq := congrFun (binarySymmetricChange_apply T (Q.col i)) 0
    exact eq.trans (zero i)
  have val : binaryPencilResultant (binarySymmetricChange T*Q)=0 := by
    simp [binaryPencilResultant,binaryOutputPairMinor_formula,change]
  have nonzero : T.det≠0 := by
    fin_cases j
    · simpa [T,w,Matrix.det_fin_two] using nj
    · simpa [T,w,Matrix.det_fin_two] using nj
  rw [binaryPencilResultant_change] at val
  exact (mul_eq_zero.mp val).resolve_left (pow_ne_zero _ nonzero)

/-- A two-dimensional output pencil with nonzero resultant on H/S. -/
def coprimeBinaryOutput {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (E S H : Submodule k (Vec k n)) : Prop :=
  E ≤ S ∧ S ≤ H ∧ finrank k H+1=n ∧
  ∃ (L : H →ₗ[k] Vec k 2) (u : S →ₗ[k] Vec k 2) (Q : Matrix (Fin 3) (Fin 2) k),
    Function.Surjective L ∧ Function.Surjective u ∧ binaryPencilResultant Q≠0 ∧
    (∀ x : H, L x=0 ↔ x.val ∈ S) ∧ (∀ s : S, u s=0 ↔ s.val ∈ E) ∧
    ∀ (s : S) (x y : H), x.val ⬝ᵥ hessian F s.val *ᵥ y.val =
      L x ⬝ᵥ binarySymmetricEntries (Q *ᵥ u s) *ᵥ L y

/-- Any two of the three Hessian evaluations transform by the
corresponding binary two-row minor on the output plane. -/
theorem coprimeBinaryOutput_originalMinor {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3)
    (a : Vec k n) (B U : Matrix (Fin 2) (Fin n) k) (Q : Matrix (Fin 3) (Fin 2) k)
    (sur : Function.Surjective (prependFlagRow a B).mulVec)
    (values : ∀ v, prependFlagRow a B *ᵥ v=0 → ∀ x y, a ⬝ᵥ x=0 → a ⬝ᵥ y=0 →
      x ⬝ᵥ hessian F v *ᵥ y = (B *ᵥ x) ⬝ᵥ binarySymmetricEntries (Q *ᵥ (U *ᵥ v)) *ᵥ (B *ᵥ y))
    (X : Fin 2 → Vec k n) (tangent : ∀ i, a ⬝ᵥ X i=0) (d : Fin 3 ⊕ Fin 2 → Fin n) (i j : Fin 3) :
    let W := prependFlagRow a B
    let T := (Matrix.of fun i ↦ B *ᵥ X i)ᵀ
    rowMinor (fromRows W ((binaryHessianRows F X).submatrix ![i,j] id)) d =
      binaryOutputPairMinor (binarySymmetricChange T*Q) i j * rowMinor (fromRows W U) d := by
  intro W T
  apply rowMinor_restrictedRows _ sur
  intro v kernel
  have evaluated : binaryHessianRows F X *ᵥ v=binarySymmetricChange T *ᵥ (Q *ᵥ (U *ᵥ v)) := by
    rw [binarySymmetricChange_apply]
    have row (i j : Fin 2) : (hessian F (X i) *ᵥ X j) ⬝ᵥ v =
        T.col i ⬝ᵥ binarySymmetricEntries (Q *ᵥ (U *ᵥ v)) *ᵥ T.col j :=
      (dotProduct_comm ..).trans ((cubicHessian_triple_swap hom (X i) v (X j)).trans
        (values v kernel _ _ (tangent i) (tangent j)))
    ext t
    fin_cases t
    · exact row 0 0
    · exact row 0 1
    · exact row 1 1
  rw [Matrix.mulVec_mulVec] at evaluated
  exact funext fun l ↦ congrFun evaluated (![i,j] l)

end DimensionGrowth
