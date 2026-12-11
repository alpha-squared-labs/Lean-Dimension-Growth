/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicVertexReduction
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRecognitionFromMinors
import Mathlib.LinearAlgebra.Matrix.Notation

/-! A codimension-two cubic comes with a two-by-three linear matrix
whose values on the cubic have rank at most one. Its kernel gives
vertex translations. When the six entries are independent this
identifies the threefold with the Segre scroll. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n d : ℕ}

private def cubicColumnEquiv (k : Type) [Field k] : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k where
  toFun y := !![y 0,y 5,-y 4; y 1,y 2,y 5+y 3]
  invFun A := ![A 0 0,A 1 0,A 1 1,A 1 2-A 0 1,-A 0 2,A 0 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv A := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]

/-- A cubic is contained in the rank-one matrix locus, and every
direction invisible to the entries translates its entire affine cone. -/
theorem minimalCubic_columnFrame [IsAlgClosed k] [CharZero k] {S : Set (Vec k (d+3))}
    (closed : closedCone S) (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d 3) :
    ∃ H : Vec k (d+3) →ₗ[k] Matrix (Fin 2) (Fin 3) k,
      (∀ x∈S,∀ i j,H x 0 i*H x 1 j=H x 0 j*H x 1 i) ∧
      ∀ v∈H.ker,∀ x∈S,x+v∈S := by
  let I := vanishingIdeal k S
  have pi := spanningCone_projectiveIdeal closed prime span (by omega)
  have full : Submodule.span k (zeroLocus k I)=⊤ := by rw [closed.1]; exact span
  obtain ⟨L,F,onto,image,⟨T⟩⟩ := minimalCubic_linearMatrix I pi full degree
  let E := T.coordinateMap L
  let H := (cubicColumnEquiv k).toLinearMap.comp E
  refine ⟨H,?_,?_⟩
  · intro x hx i j
    have h (f : Poly k (d+3)) (hf : f∈I) : eval x f=0 := hf x hx
    have ab := h _ T.minor₀₁
    have ac := h _ T.minor₀₂
    have bc := h _ T.minor₁₂
    simp only [map_sub,map_add,map_mul,eval_linearPullback] at ab ac bc
    change (cubicColumnEquiv k (E x)) 0 i * (cubicColumnEquiv k (E x)) 1 j =
      (cubicColumnEquiv k (E x)) 0 j * (cubicColumnEquiv k (E x)) 1 i
    fin_cases i <;> fin_cases j <;> simp [cubicColumnEquiv,E,CubicProjectionScrollMatrix.coordinateMap,linearFormEvaluation] <;>
      first | linear_combination ab | linear_combination -ab | linear_combination ac | linear_combination -ac
            | linear_combination bc | linear_combination -bc
  · intro z hz x hx
    have scale : E z=0 := (cubicColumnEquiv k).injective ((show cubicColumnEquiv k (E z)=0 from hz).trans (map_zero _).symm)
    exact closed.1 ▸ cubicProjection_matrixTranslations I prime full L onto rfl image T z scale x (closed.1.symm ▸ hx)

/-- Rank-at-most-one matrices of any rectangular shape with two rows
factor into a column times a row, also when the first row vanishes. -/
theorem cubicColumns_parameters (A : Matrix (Fin 2) (Fin n) k)
    (rank : ∀ i j, A 0 i*A 1 j=A 0 j*A 1 i) :
    ∃ (s t : k) (u : Vec k n), A 0=s • u ∧ A 1=t • u := by
  by_cases zero : A 0=0
  · exact ⟨0,1,A 1,by simpa using zero,by simp⟩
  obtain ⟨i,nz⟩ := Function.ne_iff.mp zero
  change A 0 i≠0 at nz
  refine ⟨1,A 1 i/A 0 i,A 0,by simp,?_⟩
  funext j
  change A 1 j=(A 1 i/A 0 i)*A 0 j
  field_simp [nz]
  linear_combination rank i j

/-- A spanning projective threefold with six independent two-by-three
matrix entries and rank-one values is the scroll of three linear blocks. -/
theorem cubicThreefold_of_injectiveColumns [Infinite k] {S : Set (Vec k 6)} (closed : algebraicSet S)
    (dim : affineDim S=4) (H : Vec k 6 →ₗ[k] Matrix (Fin 2) (Fin 3) k) (inj : Function.Injective H)
    (rank : ∀ x∈S,∀ i j,H x 0 i*H x 1 j=H x 0 j*H x 1 i) : scroll S := by
  let a (_ : Fin 3) := 1
  have dims : finrank k (Vec k 6)=finrank k (Matrix (Fin 2) (Fin 3) k) := by
    change finrank k (Vec k 6)=finrank k (Fin 2 → Vec k 3)
    simp [finrank_pi_fintype]
  let E := LinearEquiv.ofBijective H ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj⟩
  let L : Vec k 6 ≃ₗ[k] ((i : Fin 3) → Fin (a i+1) → k) := E.trans (Matrix.transposeLinearEquiv _ _ _ _)
  apply ScrollBlocks.scroll_of_minors a L closed (by exact dim)
  intro x hx i j
  have ii : i.2=0 := Subsingleton.elim _ _
  have jj : j.2=0 := Subsingleton.elim _ _
  simp only [ScrollBlocks.minor,ScrollBlocks.upper,ScrollBlocks.lower,map_sub,map_mul,ScrollBlocks.eval_entry,ii,jj,sub_eq_zero]
  exact rank x hx i.1 j.1

end DimensionGrowth
