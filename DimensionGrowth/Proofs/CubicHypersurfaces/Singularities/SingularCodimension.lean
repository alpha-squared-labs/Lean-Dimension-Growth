/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The singular-codimension and span alternatives used in the dimension-growth proof. -/

public noncomputable section
namespace DimensionGrowth
open MvPolynomial

/-- For a geometrically integral cubic in characteristic zero the affine
singular cone contains the origin and is a proper cut of the hypersurface.
This also assigns codimension n − 1 to a projectively smooth cubic. -/
theorem cubic_singularCodim_exists {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hF : geoForm 3 F) : ∃ c ≥ 1, singularCodim F c := by
  let G := geometric F
  have hG : G.IsHomogeneous 3 := hF.1.map _
  have origin {P : Poly (Alg k) n} {j : ℕ} (hP : P.IsHomogeneous (j+1)) :
      eval 0 P = 0 := by
    rw [eval_zero]
    exact hP.coeff_eq_zero (d := 0) (by simp)
  obtain ⟨i, hi⟩ : ∃ i, pderiv i G ≠ 0 := by
    by_contra! hz
    have he := hG.sum_X_mul_pderiv
    simp only [hz, mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at he
    exact hF.2.ne_zero ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))
  have hnd : ¬ G ∣ pderiv i G := by
    intro h
    have le := totalDegree_le_of_dvd_of_isDomain h hi
    rw [hG.totalDegree hF.2.ne_zero, hG.pderiv.totalDegree hi] at le
    omega
  obtain ⟨e, hdim, he⟩ := properIntersection_dimension G (pderiv i G) hF.2 hnd (singularCone G)
    ⟨0, origin hG, fun j ↦ origin (j := 1) hG.pderiv⟩ (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2 i)
  exact ⟨n-e-1, by omega, e, hdim, by omega⟩

theorem commonOtherSpans_of_cases : Inference.commonOtherSpans := by
  intro normal two four five ambient hyper linear spans K _ _ n
  constructor
  · apply ((normal K n).union <| (two K n).union <| (four K n).union <|
      (five K n).union <| (ambient K n).2.union <| (hyper K n).union (linear K n)).monoFamily
    intro F _ hf ⟨hn, _, scope⟩
    obtain ⟨c, hpos, hc⟩ := cubic_singularCodim_exists hf
    by_cases h₁ : c = 1
    · subst c; exact Or.inl ⟨by omega, Or.inl hc⟩
    right
    by_cases h₂ : c = 2
    · subst c; exact Or.inl hc
    right
    by_cases h₄ : c = 4
    · subst c; exact Or.inl hc
    right
    by_cases h₅ : 5 ≤ c
    · exact Or.inl ⟨c, h₅, hc⟩
    have he : c = 3 := by omega
    subst c
    right
    have : 4 < n := by omega
    tauto
  · intro F hn hs hf hc
    obtain ⟨⟨j, hj, h⟩, quad, _⟩ := spans K n F hn hs hf hc
    interval_cases j <;> tauto

end DimensionGrowth
