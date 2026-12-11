/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.PlanePluckerCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldPlaneFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A linear Plücker parameter plane cannot sweep an integral cubic
fourfold. In normalized coordinates each of the two directions of
its affine chart adds at most one direction to the initial vector
three-space. The whole union is therefore in a proper hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

/-- All the geometric planes represented on the affine part of a
Plücker plane lie in a single proper subspace of the original ambient
space. The hypothesis requires every parameter of the affine plane
to give actual normalized maximal minors. -/
theorem linearPluckerPlane_sweep (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (p b c : (Fin 3 → Fin 6) → k)
    (realized : ∀ s t : k, ∃ W : Vec k 9, ∀ j, planeChartPlucker e W j = p j + s*b j + t*c j) :
    ∃ H : Submodule k (Vec k 6), finrank k H ≤ 5 ∧ ∀ (W : Vec k 9) (s t : k),
      (∀ j, planeChartPlucker e W j = p j + s*b j + t*c j) → chartSection e W ⊆ (H : Set _) := by
  classical
  choose W pl using realized
  obtain ⟨a, u, d, v, entries⟩ := planePlucker_affineDirections e W p b c pl
  let extra (v : Vec k 3) := chartVector e 0 v
  let dirs : Fin 2 → Vec k 6 := ![extra u, extra v]
  let L := Submodule.span k (Set.range dirs)
  let J := chartSectionMap e (W 0 0)
  let H := LinearMap.range J ⊔ L
  have rank : finrank k H ≤ 5 := by
    have dimJ := (LinearMap.finrank_range_of_inj (chartSectionMap_injective e (W 0 0))).trans (finrank_fin_fun k)
    have dimL : finrank k L ≤ 2 := (finrank_range_le_card (R := k) dirs).trans_eq (Fintype.card_fin 2)
    exact (Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range J) L).trans (Nat.add_le_add dimJ.le dimL)
  have graph (s t : k) (z : Vec k 3) :
      chartSectionMap e (W s t) z = J z + (∑ i, z i*(s*a i)) • extra u + (∑ i, z i*(t*d i)) • extra v := by
    funext l
    obtain ⟨l, rfl⟩ := e.surjective l
    cases l with
    | inl i => simp [J, extra, chartSectionMap, chartVector]
    | inr j =>
      simp only [J, extra, chartSectionMap, LinearMap.coe_mk, AddHom.coe_mk, chartVector, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Matrix.vecMul, dotProduct]
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [entries]; ring
  refine ⟨H, rank, ?_⟩
  intro V s t params
  have eq : V = W s t := planeChartPlucker_injective e (funext fun j ↦ (params j).trans (pl s t j).symm)
  rw [eq, ← chartSectionMap_range]
  rintro _ ⟨z, rfl⟩
  have dir (i : Fin 2) : dirs i ∈ H :=
    (show L ≤ H from le_sup_right) (Submodule.subset_span (Set.mem_range_self i))
  rw [graph]
  exact H.add_mem (H.add_mem ((show LinearMap.range J ≤ H from le_sup_left) (LinearMap.mem_range_self J z))
    (H.smul_mem _ (dir 0))) (H.smul_mem _ (dir 1))

/-- Intersecting the original integral cubic with any geometric subspace
of vector rank at most five costs uniformly O_K(B^4). -/
theorem properSubspace_cubicPoints (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      ∀ H : Submodule (Alg K) (Vec (Alg K) 6), finrank (Alg K) H ≤ 5 → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {q : Point K 6 | let x := extendVec (algebraMap K (Alg K)) q.rep
        eval x F = 0 ∧ x ∈ H} B) (C*B^4) := by
  obtain ⟨C, pos, count⟩ := properCubicFourfoldSection_height_count K 1
  refine ⟨C, pos, ?_⟩
  intro F hom irr H rank B hB
  have proper : H ≠ ⊤ := by
    rintro rfl
    rw [finrank_top, finrank_fin_fun] at rank
    omega
  obtain ⟨L, lin, nz, van⟩ := linearForm_on_proper_subspace H proper
  have avoid : ¬ F ∣ L := by
    intro dvd
    have le := totalDegree_le_of_dvd_of_isDomain dvd nz
    rw [hom.totalDegree irr.ne_zero, lin.totalDegree nz] at le
    omega
  obtain ⟨finite, bound⟩ := count F L 1 hom irr lin (by decide) le_rfl avoid B hB
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ finite)).trans bound⟩
  exact fun _ hx ↦ ⟨⟨hx.1.1, van _ hx.1.2⟩, hx.2⟩

/-- Uniform height contribution of one linear Plücker parameter plane
on its pivot chart, even if the plane and its containing hyperplane
are defined only over the algebraic closure. -/
theorem linearPluckerPlane_cubicPoints (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      ∀ (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (p b c : (Fin 3 → Fin 6) → Alg K),
      (∀ s t : Alg K, ∃ W : Vec (Alg K) 9, ∀ j, planeChartPlucker e W j = p j + s*b j + t*c j) →
      ∀ B : ℝ, 1 ≤ B → CardBound (atHeight {q : Point K 6 | let x := extendVec (algebraMap K (Alg K)) q.rep
        eval x F = 0 ∧ ∃ W s t, (∀ j, planeChartPlucker e W j = p j + s*b j + t*c j) ∧ x ∈ chartSection e W} B)
        (C*B^4) := by
  obtain ⟨C, pos, count⟩ := properSubspace_cubicPoints K
  refine ⟨C, pos, ?_⟩
  intro F hom irr e p b c family B hB
  obtain ⟨H, rank, sweep⟩ := linearPluckerPlane_sweep e p b c family
  obtain ⟨finite, bound⟩ := count F hom irr H rank B hB
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ finite)).trans bound⟩
  rintro q ⟨⟨onF, W, s, t, param, inside⟩, height⟩
  exact ⟨⟨onF, sweep W s t param inside⟩, height⟩

end DimensionGrowth
