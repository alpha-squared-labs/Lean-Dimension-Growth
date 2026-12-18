/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen
public import DimensionGrowth.Proofs.Algebra.Polynomials.PowerSubstitution
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import TauCeti.Algebra.MvPolynomial.Degrees

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryFrameSpecialization
import Mathlib.Tactic

/-! Exact endpoint. Adapted from TernaryFrameSpecialization. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane


variable {k l : Type} [Field k] [Field l] [CharZero k] [CharZero l] {m n D : ℕ}

set_option maxHeartbeats 700000 in
theorem boundedNormals (φ : k →+* l) (P : Poly l n) (np : P ≠ 0) (deg : P.totalDegree ≤ D)
    (v : Fin (m+1) → Vec k n) (ind : LinearIndependent k v) :
    ∃ (z : Vec k n) (t : Fin (m+1) → Fin (D+2)), eval (φ ∘ z) P ≠ 0 ∧
      (t 0).val ≠ 0 ∧ ∀ i, v i ⬝ᵥ z = ((t i).val:k) := by
  obtain ⟨w,hit⟩ := boundedPolynomialValue P np deg
  let z₀ : Vec k n := fun i ↦ ((w i).val:k)
  have ev : eval (φ ∘ z₀) P ≠ 0 := by simpa only [z₀,Function.comp_def,map_natCast] using hit
  have sur : Function.Surjective (Matrix.of v).mulVec := ind.mulVec_surjective
  choose u hu using fun i ↦ sur (Pi.single i (1:k))
  let b (i) := v i ⬝ᵥ z₀
  let A (j : Fin n) : Poly l (m+1) :=
    C (φ (z₀ j)) + ∑ i, (X i - C (φ (b i))) * C (φ (u i j))
  let Q := aeval A P
  have spec (s : Vec k (m+1)) : eval (φ ∘ s) Q =
      eval (φ ∘ (z₀ + ∑ i, (s i - b i) • u i)) P := by
    change aeval (R := l) (φ ∘ s) (aeval _ P) = _
    rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    congr 2
    funext j
    simp [A,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  have nq : Q ≠ 0 := by
    intro h
    have s := spec b
    simp only [h,map_zero,sub_self,zero_smul,Finset.sum_const_zero,add_zero] at s
    exact ev s.symm
  have qdeg : Q.totalDegree ≤ D := by
    apply le_trans _ deg
    apply (totalDegree_aeval_le (D:=1) P ?_).trans_eq (mul_one _)
    intro j _
    apply (totalDegree_add ..).trans
    refine max_le (by simp) (totalDegree_finsetSum_le ?_)
    intro i _
    exact (totalDegree_mul ..).trans (by
      rw [totalDegree_C,add_zero]
      exact (totalDegree_sub ..).trans (by simp))
  obtain ⟨t,h⟩ := boundedPolynomialValue (d:=D+1) (Q*X 0) (mul_ne_zero nq (X_ne_zero _))
    ((totalDegree_mul ..).trans (Nat.add_le_add qdeg (TauCeti.totalDegree_X_le _)))
  rw [map_mul,eval_X] at h
  let s (i : Fin (m+1)) := ((t i).val:k)
  refine ⟨z₀ + ∑ i, (s i - b i) • u i,t,?_,?_,?_⟩
  · rw [←spec]
    simpa only [s,Function.comp_def,map_natCast] using (left_ne_zero_of_mul h)
  · exact Nat.cast_ne_zero.mp (right_ne_zero_of_mul h)
  intro i
  have dual (j) : v i ⬝ᵥ u j = (Pi.single j (1:k) : Vec k (m+1)) i := congrFun (hu j) i
  rw [dotProduct_add,dotProduct_sum]
  simp [dotProduct_smul,dual,Pi.single_apply,b,s]

end DimensionGrowth.SharpPlane
