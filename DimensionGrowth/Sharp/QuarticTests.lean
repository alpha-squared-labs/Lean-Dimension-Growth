/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.QuarticFrameSum
import Mathlib.Tactic

/-! The geometric hypotheses concern only proper, integral sections. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane
open SharpConic SharpQuartic


variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def lineTest (F : Poly K n) (g : ℕ) : Prop :=
  ∃ V : Set (Vec (Alg K) (4*n)), complexity V g ∧ dimAtMost V ((4*n-1:ℕ):ℤ) ∧
    ∀ z : Fin 4 → Vec K n, LinearIndependent K z →
      let U := Submodule.span K (Set.range z)
      ¬ SharpPencil.bad F 4 U → ∀ I : Finset (Submodule K (Vec K n)),
      (∀ W ∈ I, W ∈ onLines F ∧ W ≤ U) → g < I.card → geometricFrame z ∈ V

def conicTest (F : Poly K n) (g : ℕ) (L : ℝ) : Prop :=
  ∃ V : Set (Vec (Alg K) (4*n)), complexity V g ∧ dimAtMost V ((4*n-1:ℕ):ℤ) ∧
    ∀ z : Fin 4 → Vec K n, LinearIndependent K z → geometricFrame z ∉ V →
      let U := Submodule.span K (Set.range z)
      ¬ SharpPencil.bad F 4 U → ∀ b : Basis (Fin 4) K U,
        familyBound (linearPullback (frameEmbedding b) F) (1/2) L

def atypical (F : Poly K n) (L : ℝ) (U : Submodule K (Vec K n)) : Bool :=
  decide (¬∀ b : Basis (Fin 4) K U, familyBound (linearPullback (frameEmbedding b) F) (1/2) L)

theorem longScale (r A B : ℝ) (hr : 6 ≤ r) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    let D := B^(1-1/r)
    let R := A*B^(sectionPower r)
    1 ≤ D ∧ D ≤ B^2 ∧ 1 ≤ R ∧ R ≤ A*B ∧
    B^2/D*R^(r+1) ≤ A^(r+1)*B^(r-1) ∧
    B^2/Real.sqrt D*R^(r+1/2) ≤ A^(r+1/2)*B^(r-1) := by
  intro D R
  obtain ⟨qp,q1,a,b,_⟩ := timeBounds hr
  have bp := zero_lt_one.trans_le hb
  have ap := zero_lt_one.trans_le ha
  have rp : 0 < r := by linarith
  have alpha : 0 ≤ 1-1/r := sub_nonneg.mpr ((div_le_iff₀ rp).mpr (by linarith))
  have cut : R ≤ A*B := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hb q1.le).trans_eq (Real.rpow_one B)) ap.le
  refine ⟨Real.one_le_rpow hb alpha,?_,one_le_mul_of_one_le_of_one_le ha
    (Real.one_le_rpow hb qp.le),cut,?_,?_⟩
  · rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith [show 0 < 1/r by positivity])
  · unfold D R
    rw [←Real.rpow_two B,←Real.rpow_sub bp,Real.mul_rpow ap.le (Real.rpow_nonneg bp.le _),
      ←Real.rpow_mul bp.le,mul_left_comm,←Real.rpow_add bp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb a.le) (by positivity)
  · unfold D R
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul bp.le,←Real.rpow_two B,←Real.rpow_sub bp,
      Real.mul_rpow ap.le (Real.rpow_nonneg bp.le _),←Real.rpow_mul bp.le,mul_left_comm,←Real.rpow_add bp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (by positivity)

end DimensionGrowth.SharpPlane
