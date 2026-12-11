/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Elimination from two equations that are linear in the same projection
coordinate. The quartic resultant and its differential vanish on every
rank-defect point, including points on the exceptional hyperplane. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

theorem gradientAt_addMultiple {Q G M : Poly k n} {x : Vec k n} (van : eval x Q=0) (j : Fin n) :
    gradientAt (G+M*Q) x j=gradientAt G x j+eval x M*gradientAt Q x j := by
  simp [gradientAt,Derivation.leibniz,smul_eq_mul,van]

/-- Pullback of the two defining equations followed by adding a multiple
of the first to the second preserves every point of Jacobian rank below two. -/
theorem singularPair_pullback_addMultiple (Q G : Poly k n) (E : Vec k m →ₗ[k] Vec k n)
    (M : Poly k m) (x : Vec k m) (on : E x∈singularCI ![Q,G]) :
    x∈singularCI ![linearPullback E Q,linearPullback E G+M*linearPullback E Q] := by
  let T : Fin 2 → Poly k n := ![Q,G]
  let T' := fun i ↦ linearPullback E (T i)
  have jac : jacobian T' x=jacobian T (E x)*E.toMatrix' := by
    ext i j
    exact gradientAt_linearPullback E (T i) x j
  have low : x∈singularCI T' := ⟨fun i ↦ (eval_linearPullback ..).trans (on.1 i),
    jac ▸ (rank_mul_le_left ..).trans_lt on.2⟩
  have coords : T'=![linearPullback E Q,linearPullback E G] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨q,g,minor⟩ := (innerProjection_pairCriterion _ _ x).mp (coords ▸ low)
  apply (innerProjection_pairCriterion ..).mpr
  refine ⟨q,by rw [map_add,map_mul,q,g,mul_zero,add_zero],fun i j ↦ ?_⟩
  rw [gradientAt_addMultiple q,gradientAt_addMultiple q]
  linear_combination minor i j

/-- At a common zero with dependent rows the eliminant is singular even
when its leading coefficient vanishes. -/
theorem innerPencilDiscriminant_singular (L A B C : Poly k n) (v : k) (y : Vec k n)
    (on : Fin.cons v y∈singularCI ![innerProjectionForm L A,innerProjectionForm B C]) :
    y∈singularCone (L*C-B*A) := by
  obtain ⟨q,g,minor⟩ := (innerProjection_pairCriterion ..).mp on
  rw [innerProjectionForm_eval] at q g
  refine ⟨?_,fun i ↦ ?_⟩
  · rw [map_sub,map_mul,map_mul]
    linear_combination eval y L*g-eval y B*q
  · have row := minor 0 i.succ
    simp only [innerProjectionForm_gradient,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at row
    change gradientAt (L*C-B*A) y i=0
    simp only [gradientAt,map_sub,Derivation.leibniz,map_add,smul_eq_mul,map_mul] at row ⊢
    linear_combination eval y (pderiv i L)*g-eval y (pderiv i B)*q+row

/-- A nonzero linear coefficient and a relatively prime pair rule out the
identically zero resultant. -/
theorem innerPencilDiscriminant_ne_zero {L A B C : Poly k n} (lin : L.IsHomogeneous 1) (nonzero : L≠0)
    (hom : (innerProjectionForm L A).IsHomogeneous 2) (irr : Irreducible (innerProjectionForm L A))
    (proper : ¬innerProjectionForm L A ∣ innerProjectionForm B C) : L*C-B*A≠0 := by
  intro zero
  let Q := innerProjectionForm L A
  let l := rename (R:=k) Fin.succ L
  have identity : l*innerProjectionForm B C-rename Fin.succ B*Q=rename Fin.succ (L*C-B*A) := by
    simp only [l,Q,innerProjectionForm,map_sub,map_mul]
    ring
  rw [zero,map_zero,sub_eq_zero] at identity
  have split := irr.prime.dvd_mul.mp (show Q∣l*innerProjectionForm B C from identity ▸ dvd_mul_left ..)
  rcases split with small|bad
  · have neq : l≠0 := fun eq ↦ nonzero ((rename_injective _ (Fin.succ_injective n)) (eq.trans (map_zero _).symm))
    have cap := totalDegree_le_of_dvd_of_isDomain small neq
    have deg := hom.totalDegree irr.ne_zero
    have one : l.totalDegree≤1 := (totalDegree_rename_le Fin.succ L).trans lin.totalDegree_le
    omega
  · exact proper bad

end DimensionGrowth
