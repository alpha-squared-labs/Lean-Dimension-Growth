/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierSeparatingCoordinateRelations
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonJacobianCharts
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Simultaneous separating equations for the coordinates outside a
transcendence basis. Their Jacobian minor is diagonal on the ambient
polynomial ring, and its bounded degree is uniform in the component. -/
public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n r s D : ℕ}
    (x : Fin n → F) (a : Fin r ↪ Fin n) (c : Fin s ↪ Fin n) (disj : ∀ i, c i ∉ Set.range a)

include disj in
/-- The minor that cuts out the smooth chart is nonzero at the specified
generic point, and its degree is bounded before choosing its coefficients. -/
theorem componentJacobian_of_simpleRelations
    (rel : ∀ j : Fin s, ∃ Q : Poly k (r+1), Q.totalDegree ≤ D ∧
      aeval (x ∘ Fin.cons (c j) a) Q = 0 ∧ aeval (x ∘ Fin.cons (c j) a) (pderiv 0 Q) ≠ 0) :
    ∃ g : Fin s → Poly k n, (∀ i, (g i).totalDegree ≤ D ∧ aeval x (g i) = 0) ∧
      (Marmon.jacobianMinor g c).totalDegree ≤ s*D ∧ aeval x (Marmon.jacobianMinor g c) ≠ 0 := by
  classical
  choose Q deg root der using rel
  let v (i : Fin s) : Fin (r+1) → Fin n := Fin.cons (c i) a
  let g (i : Fin s) := rename (v i) (Q i)
  let h (i : Fin s) := rename (v i) (pderiv 0 (Q i))
  have diag (i : Fin s) : pderiv (c i) (g i) = h i :=
    pderiv_rename (Fin.cons_injective_of_injective (disj i) a.injective) 0 (Q i)
  have off (i j : Fin s) (ne : i ≠ j) : pderiv (c i) (g j) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro mem
    obtain ⟨t,_,eq⟩ := mem_vars_rename (v j) (Q j) mem
    refine Fin.cases (fun eq ↦ ne (c.injective eq.symm)) (fun u eq ↦ disj i ⟨u,eq⟩) t eq
  have mat : Matrix.of (fun i j ↦ pderiv (c i) (g j)) = Matrix.diagonal h := by
    apply Matrix.ext
    intro i j
    by_cases eq : i = j
    · subst j
      simpa using diag i
    · simpa [Matrix.diagonal_apply_ne _ eq] using off i j eq
  have det : Marmon.jacobianMinor g c = ∏ i, h i := by rw [Marmon.jacobianMinor,mat,Matrix.det_diagonal]
  refine ⟨g,fun i ↦ ⟨(totalDegree_rename_le ..).trans (deg i),by simpa [g,v,aeval_rename] using root i⟩,?_,?_⟩
  · rw [det]
    have b (i) : (h i).totalDegree ≤ D := (totalDegree_rename_le ..).trans
      ((totalDegree_pderiv_le ..).trans ((Nat.sub_le ..).trans (deg i)))
    exact (totalDegree_finsetProd ..).trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ b i))
  · rw [det,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by simpa [h,v,aeval_rename] using der i)

/-- Every independent coordinate projection has a bounded minor at the
generic point of each component, simultaneously for all bounded input sets. -/
theorem uniform_componentJacobianCut (b n r : ℕ) :
    ∃ D : ℕ, ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
      D < ringChar k → ∀ (S : Set (Vec k n)), complexity S b → dimAtMost S r →
      ∀ (x : Fin n → F), (∀ g ∈ vanishingIdeal k S, aeval x g = 0) →
      ∀ a : Fin r ↪ Fin n, AlgebraicIndependent k (x ∘ a) →
      ∀ (s : ℕ) (c : Fin s ↪ Fin n), (∀ i, c i ∉ Set.range a) →
      ∃ g : Fin s → Poly k n, (∀ i, (g i).totalDegree ≤ D ∧ aeval x (g i) = 0) ∧
        (Marmon.jacobianMinor g c).totalDegree ≤ s*D ∧ aeval x (Marmon.jacobianMinor g c) ≠ 0 := by
  obtain ⟨D,rel⟩ := uniform_simpleCoordinateRelations b n r
  exact ⟨D,fun k F _ _ _ _ large S size dim x vanish a ind s c disj ↦
    componentJacobian_of_simpleRelations x a c disj (fun i ↦ rel k F large S size dim x vanish a ind (c i))⟩

end DimensionGrowth.Fourier
