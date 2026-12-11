/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonCurveSectionEstimate

/-! A rational point on the original smooth projective complete intersection
over every sufficiently large finite field, uniformly in its coefficients. -/

public noncomputable section
namespace DimensionGrowth.Marmon

/-- Smooth projective complete intersections of dimension at least two have
a point over their field of definition once its cardinality exceeds a bound
in the number of coordinates, the codimension and the degree bound. -/
theorem projectivePoint_largeField (n r b : ℕ) (high : 2 < n-r) :
    ∃ Q : ℕ, ∀ (k : Type) [Field k] [Fintype k], Q < Fintype.card k →
      ∀ (fs : Fin r → Poly k n) (ds : Fin r → ℕ),
      (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
      affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 → (projectiveLocus fs).Nonempty := by
  classical
  let t := n-r-2
  have curve : n-(r+t) = 2 := by dsimp only [t]; omega
  obtain ⟨q₀,density⟩ := smoothSectionDensity_allFields n r b (by omega)
  obtain ⟨C,hC,count⟩ := smoothProjectiveCurve_count n (r+t) (max 1 b) curve
  obtain ⟨q₁,hq₁⟩ := exists_nat_gt (C^2)
  refine ⟨max q₀ q₁,fun k _ _ large fs ds deg dim smooth ↦ ?_⟩
  have sing : dimAtMost (singularCI (fun i ↦ geometric (fs i))) t := by
    rcases smooth with empty | ⟨d,hd,le⟩
    · exact Or.inl empty
    · exact Or.inr ⟨d,hd,by omega⟩
  have many := density k trivial ((le_max_left ..).trans_lt large) fs ds deg dim t
    (by dsimp only [t]; omega) (by dsimp only [t]; omega) sing
  have existsCut : ({A : Fin t → Vec k n | smoothSection fs A} : Set _).Nonempty := by
    apply (Set.ncard_pos (Set.toFinite _)).mp
    have : 0 < Fintype.card (Fin t → Vec k n) := Fintype.card_pos
    omega
  obtain ⟨A,hA⟩ := existsCut
  have cut : smoothSection fs A := hA
  have est := count k (sectionForms fs A) (Fin.append ds (fun _ : Fin t ↦ 1))
    (sectionForms_degrees fs A ds deg) cut.1 cut.2
  have positive : (projectiveLocus (sectionForms fs A)).Nonempty := by
    apply (Set.ncard_pos (Set.toFinite _)).mp
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have qpos : 0 < residueSize k := by
      change 0 < (Fintype.card k : ℝ)
      exact_mod_cast Fintype.card_pos (α := k)
    have hq : C^2 < residueSize k := hq₁.trans (by
      change (q₁ : ℝ) < (Fintype.card k : ℝ)
      exact_mod_cast (le_max_right q₀ q₁).trans_lt large)
    have hsqrt := Real.sq_sqrt qpos.le
    have strict : C < √(residueSize k) := by nlinarith [Real.sqrt_nonneg (residueSize k)]
    rw [hz,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)] at est
    nlinarith [mul_nonneg (sub_nonneg.mpr strict.le) (Real.sqrt_nonneg (residueSize k))]
  obtain ⟨x,hx⟩ := positive
  refine ⟨x,?_⟩
  intro i
  simpa [sectionForms] using hx (Fin.castAdd t i)

end DimensionGrowth.Marmon
