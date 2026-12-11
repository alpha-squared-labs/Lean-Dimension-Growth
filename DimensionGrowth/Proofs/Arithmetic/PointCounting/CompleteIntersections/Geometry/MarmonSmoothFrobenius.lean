/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLefschetzComplement
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneCurveTraceWeights
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Point counts of smooth projective complete intersections from
cohomology. Only the cohomology below the middle degree is compared
with projective space. Poincaré duality computes the higher traces,
and a uniform bound on the total middle Betti number suffices. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth.Marmon

/-- The cohomology of projective space at an ordinary degree, after a
complex embedding of the coefficient field. -/
def TateDegree (q i : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] (F : Module.End ℂ V) : Prop :=
  if i % 2 = 0 then finrank ℂ V = 1 ∧ F = (q : ℂ)^(i/2) • 1 else Subsingleton V

/-- A perfect Frobenius pairing into the d-th Tate line recovers the
upper cohomology from the known lower cohomology. -/
theorem tateDegree_of_duality {q d i : ℕ} (positive : 0 < q) (low : i ≤ d)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (F : Module.End ℂ V) (G : Module.End ℂ W) (e : W ≃ₗ[ℂ] Dual ℂ V)
    (pair : ∀ x y, e (G x) (F y) = (q : ℂ)^d * e x y) (h : TateDegree q i F) :
    TateDegree q (2*d-i) G := by
  have parity : (2*d-i)%2 = i%2 := by omega
  unfold TateDegree at h ⊢
  rw [parity]
  split at h
  · rename_i even
    rw [ite_eq_left even]
    refine ⟨e.finrank_eq.trans (by simpa using h.1), ?_⟩
    ext x
    apply e.injective
    ext y
    have v := pair x y
    rw [h.2] at v
    simp only [LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_eq_mul] at v ⊢
    have ex : i/2+(2*d-i)/2 = d := by omega
    apply mul_left_cancel₀ (pow_ne_zero (i/2) (show (q : ℂ) ≠ 0 by exact_mod_cast positive.ne'))
    calc
      _ = (q : ℂ)^d * e x y := v
      _ = _ := by
        conv_lhs => rw [← ex, pow_add]
        exact mul_assoc ..
  · rename_i odd
    rw [ite_eq_right odd]
    let _ := h
    exact e.injective.subsingleton

private def ambient (q i : ℕ) : ℂ := if i%2=0 then (q : ℂ)^(i/2) else 0

private theorem signedTrace_tate {q i : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : Module.End ℂ V) (h : TateDegree q i F) :
    (-1 : ℂ)^i * LinearMap.trace ℂ V F = ambient q i := by
  unfold TateDegree at h
  unfold ambient
  split at h
  · rename_i even
    have ei : Even i := Nat.even_iff.mpr even
    simp [even, ei.neg_one_pow, h.2, LinearMap.trace_one, h.1]
  · rename_i odd
    let _ := h
    simp [odd, Subsingleton.elim F 0]

private theorem ambient_sum (q d : ℕ) : (∑ i ∈ Finset.range (2*d+1), ambient q i) =
    ∑ j ∈ Finset.range (d+1), (q : ℂ)^j := by
  induction d with
  | zero => simp [ambient]
  | succ d ih =>
    rw [show 2*(d+1)+1 = (2*d+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (n := d+1)]
    simp only [ambient, show (2*d+1)%2 = 1 by omega, show (2*d+1+1)%2 = 0 by omega,
      show (2*d+1+1)/2 = d+1 by omega, ite_eq_left, one_ne_zero, ite_false, add_zero]

/-- The geometric data required over one finite field. A uniform
middle rank bound is imposed separately, before choosing the field. -/
structure SmoothFrobenius (q d points : ℕ) where
  H : ℕ → Type
  [additive : ∀ i, AddCommGroup (H i)]
  [moduleSpace : ∀ i, Module ℂ (H i)]
  [finite : ∀ i, FiniteDimensional ℂ (H i)]
  F : ∀ i, Module.End ℂ (H i)
  traceFormula : (points : ℂ) = ∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i * LinearMap.trace ℂ (H i) (F i)
  lower : ∀ i < d, TateDegree q i (F i)
  duality : ∀ i < d, H (2*d-i) ≃ₗ[ℂ] Dual ℂ (H i)
  pairing : ∀ i (hi : i < d) x y,
    duality i hi (F (2*d-i) x) (F i y) = (q : ℂ)^d * duality i hi x y
  middleWeight : ∀ z ∈ (F d).charpoly.roots, ‖z‖ ≤ (q : ℝ)^((d : ℝ)/2)

attribute [local instance] SmoothFrobenius.additive SmoothFrobenius.moduleSpace SmoothFrobenius.finite

/-- The error at the ground field is bounded by the middle rank plus
one times q^{d/2}, also in dimension zero. -/
theorem SmoothFrobenius.count {q d N : ℕ} (A : SmoothFrobenius q d N) (positive : 0 < q) :
    |(N : ℝ) - ∑ j ∈ Finset.range (d+1), (q : ℝ)^j| ≤
      (finrank ℂ (A.H d)+1 : ℝ)*(q : ℝ)^((d : ℝ)/2) := by
  let tr := fun i ↦ (-1 : ℂ)^i * LinearMap.trace ℂ (A.H i) (A.F i)
  have away (i) (hi : i ∈ Finset.range (2*d+1)) (ne : i ≠ d) : tr i = ambient q i := by
    apply signedTrace_tate
    by_cases low : i < d
    · exact A.lower i low
    · have bound := Finset.mem_range.mp hi
      have below : 2*d-i < d := by omega
      have h := tateDegree_of_duality positive below.le _ _ (A.duality _ below) (A.pairing _ below) (A.lower _ below)
      rwa [show 2*d-(2*d-i) = i by omega] at h
  have formula : (N : ℂ) - ∑ j ∈ Finset.range (d+1), (q : ℂ)^j = tr d - ambient q d := by
    rw [A.traceFormula, ← ambient_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))
    intro i hi ne
    exact sub_eq_zero.mpr (away i hi ne)
  let w := (q : ℝ)^((d : ℝ)/2)
  have middle := Deligne.norm_trace_of_root_bound (RingHom.id ℂ) (A.F d) (b := w) (by
    simpa [w] using A.middleWeight)
  have baseline : ‖ambient q d‖ ≤ w := by
    unfold ambient
    split
    · rename_i even
      have i : d = 2*(d/2) := by omega
      have scale : (d : ℝ)/2 = (d/2 : ℕ) := by
        have h : (d : ℝ) = 2*((d/2 : ℕ) : ℝ) := by exact_mod_cast i
        linarith
      simp [w, scale]
    · simp [w, Real.rpow_nonneg]
  calc
    _ = ‖(N : ℂ) - ∑ j ∈ Finset.range (d+1), (q : ℂ)^j‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    _ ≤ ‖tr d‖ + ‖ambient q d‖ := by
      rw [formula]
      exact norm_sub_le ..
    _ ≤ finrank ℂ (A.H d)*w + w := add_le_add (by simpa [tr] using middle) baseline
    _ = _ := by ring

/-- The smooth estimate, and hence MARMON, needs a uniform bound only
on the middle cohomology of each smooth projective complete intersection. -/
def SmoothFrobeniusRealization : Prop :=
  ∀ n r b : ℕ, r < n → ∃ D : ℕ, ∀ (k : Type) [Field k] [Fintype k], Fintype.card k = ringChar k →
    ∀ (fs : Fin r → Poly k n) (ds : Fin r → ℕ),
    (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
    affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
    dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 →
    ∃ A : SmoothFrobenius (Fintype.card k) (n-r-1) (projectiveLocus fs).ncard,
      finrank ℂ (A.H (n-r-1)) ≤ D

theorem smoothProjectiveEstimate_of_frobenius (realization : SmoothFrobeniusRealization) : SmoothProjectiveEstimate := by
  intro n r b room
  obtain ⟨D, models⟩ := realization n r b room
  refine ⟨(D : ℝ)+1,by positivity,?_⟩
  intro k _ _ prime fs ds degrees dim smooth
  obtain ⟨A, bound⟩ := models k prime fs ds degrees dim smooth
  have e : (((n-r-1 : ℕ) : ℝ)) = n-(r : ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have s : n-r-1+1 = n-r := by omega
  have h := A.count Fintype.card_pos
  rw [s,e] at h
  have rank : (finrank ℂ (A.H (n-r-1)) : ℝ) ≤ (D : ℝ) := by exact_mod_cast bound
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add rank (le_refl 1))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- This implication uses no étale realization shared with the other inputs. -/
theorem affineCompleteIntersection_of_frobenius (H : SmoothFrobeniusRealization) :
    Claim.affineCompleteIntersection :=
  affineCompleteIntersection_of_projective (projectiveEstimate_of_smoothSections
    (smoothProjectiveEstimate_of_frobenius H) smoothSectionDensity)

end DimensionGrowth.Marmon
