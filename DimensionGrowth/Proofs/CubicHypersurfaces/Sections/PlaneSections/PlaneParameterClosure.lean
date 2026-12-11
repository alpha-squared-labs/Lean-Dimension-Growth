/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.PlanePluckerCone
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree

/-! The projective closure of the Fano parameter chart in the coordinates
used for the relative height. Inside the pivot chart every point of the
closure still represents an actual plane. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- A point of the closure with pivot one can be reconstructed from its
nine replacement minors, even when it fails the open Fano condition. -/
theorem planePlucker_normalized_closure (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (S : Set (Vec k 9))
    {z : Vec k 216} (hz : z ∈ zeroLocus k (vanishingIdeal k (planePluckerCone e S)))
    (unit : z (planePivot e) = 1) : ∃ W, planePluckerVector e W = z := by
  obtain ⟨a, entry⟩ := planePlucker_entryIndices (k := k) e
  obtain ⟨m, minor⟩ := planePluckerVector_polynomial (k := k) e
  refine ⟨z ∘ a, funext fun j ↦ ?_⟩
  let f : Poly k 216 := rename a (m j) - X j
  obtain ⟨F, hom, evaluate⟩ := homogeneous_test_on_pivot (planePivot e) f
  have van : F ∈ vanishingIdeal k (planePluckerCone e S) := by
    rintro _ ⟨W, _, s, rfl⟩
    change eval (s • planePluckerVector e W) F = 0
    rw [hom.eval_smul, evaluate _ (planePluckerVector_pivot e W)]
    simp only [f, map_sub, eval_rename, eval_X, entry, minor, sub_self, mul_zero]
  have eq := (evaluate z unit).symm.trans (show eval z F = 0 from hz _ van)
  simpa only [f, map_sub, eval_rename, eval_X, minor, sub_eq_zero] using eq

/-- For any bounded-complexity family of chart dimension at most two,
the projective closure has a uniform degree budget, including pieces
of lower dimension. Each retained prime meets the pivot chart. -/
theorem planePluckerCone_degreeCover (b : ℕ) : ∃ M, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (S : Set (Vec k 9)), complexity S b → dimAtMost S 2 →
    let I := vanishingIdeal k (planePluckerCone e S)
    ∃ l : List (Ideal (Poly k 216) × ℕ × ℕ), (l.map (fun t ↦ t.2.2)).sum ≤ M ∧
      (∀ t ∈ l, I ≤ t.1 ∧ IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧
        DimDegree t.1 t.2.1 t.2.2 ∧ t.2.1 ≤ 2 ∧ X (planePivot e) ∉ t.1) ∧
      ∀ z : Vec k 216, z ≠ 0 → (z ∈ zeroLocus k I ↔ ∃ t ∈ l, z ∈ zeroLocus k t.1) := by
  obtain ⟨B, geometry⟩ := planePluckerCone_geometry b
  refine ⟨B*(B+1)^B, ?_⟩
  intro k _ _ e S cb db
  obtain ⟨cx, dim⟩ := geometry k e S cb db
  obtain ⟨l, total, pieces, covers⟩ := constructibleCone_chartDegree (N := 215)
    (planePluckerCone e S) cx (planePivot e) (by
      rintro _ ⟨W, _, s, rfl⟩ nz
      have ns : s ≠ 0 := fun eq ↦ nz (eq ▸ zero_smul _ _)
      simpa only [Pi.smul_apply, smul_eq_mul, planePluckerVector_pivot, mul_one] using ns)
    (by rintro a _ ⟨W, hw, s, rfl⟩; exact ⟨W, hw, a*s, mul_smul ..⟩)
  refine ⟨l, total, ?_, covers⟩
  intro t ht
  obtain ⟨le, prime, pos, deg, pivot⟩ := pieces t ht
  have d := (ringKrullDim_le_of_surjective (Ideal.Quotient.factor le)
    (Ideal.Quotient.factor_surjective le)).trans (affineDim_le_of_dimAtMost (d := 3) dim)
  rw [coneDimension_of_dimDegree _ prime deg] at d
  have nat : t.2.1+1 ≤ 3 := by exact_mod_cast d
  exact ⟨le, prime, pos, deg, by omega, pivot⟩

/-- Uniformity is in the cubic itself and in the choice of pivot, with
the exceptional form chosen once before all the pivot charts. -/
theorem cubicFourfold_parameterDegreeCover :
    ∃ M, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 6),
    F.IsHomogeneous 3 → Irreducible F → 5 ≤ effective F → dimAtMost (singularCone F) 3 →
    ∃ (r : ℕ) (G : Poly k 6), 0 < r ∧ r ≤ 6935 ∧ G.IsHomogeneous r ∧ ¬ F ∣ G ∧
      ∀ e : Fin 3 ⊕ Fin 3 ≃ Fin 6,
      let I := vanishingIdeal k (planePluckerCone e (cubicPlanesMeetingOpen F G e))
      ∃ l : List (Ideal (Poly k 216) × ℕ × ℕ), (l.map (fun t ↦ t.2.2)).sum ≤ M ∧
        (∀ t ∈ l, I ≤ t.1 ∧ IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧
          DimDegree t.1 t.2.1 t.2.2 ∧ t.2.1 ≤ 2 ∧ X (planePivot e) ∉ t.1) ∧
        ∀ z : Vec k 216, z ≠ 0 → (z ∈ zeroLocus k I ↔ ∃ t ∈ l, z ∈ zeroLocus k t.1) := by
  obtain ⟨b, charts⟩ := cubicFourfold_planeParameterCharts
  obtain ⟨M, cover⟩ := planePluckerCone_degreeCover b
  refine ⟨M, ?_⟩
  intro k _ _ _ F hom irr rank sing
  obtain ⟨r, G, pos, small, hg, proper, bounds⟩ := charts k F hom irr rank sing
  exact ⟨r, G, pos, small, hg, proper, fun e ↦ cover k e _ (bounds e).1 (bounds e).2⟩

end DimensionGrowth
