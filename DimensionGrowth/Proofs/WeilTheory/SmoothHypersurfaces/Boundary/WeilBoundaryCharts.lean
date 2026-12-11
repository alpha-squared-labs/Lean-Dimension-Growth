/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseParameters
public import Mathlib.RingTheory.Etale.StandardEtale
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import TauCeti.RingTheory.Etale.AdjoinRoot

/-! Étale boundary coordinates in Deligne, *La conjecture de Weil I*,
(8.7) and (8.8), pp. 304–305. The variable `z` cuts out infinity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.WeilDeformation

section Kummer
open Polynomial
variable {R : Type*} [CommRing R] (h : Rˣ) (d : ℕ)

/-- Off the leading hypersurface the numerator is a unit. A degree `d`
finite free étale cover extracts its `d`th root. Multiplication by the
inverse root changes the boundary coordinate by a unit, with the identity
`h · (z / root)^d = z^d` even before restricting to `z ≠ 0`. -/
theorem tameBoundaryCoordinate [Nontrivial R] (positive : d ≠ 0) (tame : IsUnit (d : R)) :
    let f : R[X] := Polynomial.X^d-Polynomial.C (h : R)
    let B := AdjoinRoot f
    Module.Free R B ∧ Module.finrank R B = d ∧ Algebra.IsStandardEtale R B ∧
      ∃ u : Bˣ, (u : B)^d = algebraMap R B h ∧ ∀ z : B,
        algebraMap R B h * (z * (↑(u⁻¹) : B))^d = z^d := by
  intro f B
  have monic : f.Monic := monic_X_pow_sub_C _ positive
  have root : (AdjoinRoot.root f)^d = algebraMap R B (h : R) := by
    exact sub_eq_zero.mp (by simpa [f,Polynomial.eval₂_sub,← AdjoinRoot.algebraMap_eq] using AdjoinRoot.eval₂_root f)
  have hu : IsUnit (AdjoinRoot.root f) := (isUnit_pow_iff positive).mp (root ▸ h.isUnit.map (algebraMap R B))
  refine ⟨monic.free_adjoinRoot, ?_, monic.isStandardEtale_adjoinRoot (separable_X_pow_sub_C_unit h tame),
    hu.unit, root, ?_⟩
  · rw [(AdjoinRoot.powerBasis' monic).finrank,AdjoinRoot.powerBasis'_dim]
    exact natDegree_X_pow_sub_C _
  · intro z
    have power : (↑hu.unit : B)^d = algebraMap R B h := root
    rw [← power,mul_pow,mul_left_comm,← mul_pow,Units.mul_inv,one_pow,mul_one]
end Kummer

open MvPolynomial
/-- On each projective chart at a point of the leading hypersurface,
some derivative in an affine chart direction is nonzero. This tests the
actual parameter open of the universal family. -/
theorem transverseBoundaryDirection (k : Type) [Field k] (m d : ℕ)
    {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    (F : Poly K (m+1)) (deg : F.totalDegree ≤ d+1)
    (good : Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom)
      (IsLocalRing.closedPoint K) ∈ parameterOpen k m d)
    (x : Vec K (m+1)) (i : Fin (m+1)) (pivot : x i ≠ 0)
    (onBoundary : eval x (homogeneousComponent (d+1) F) = 0) :
    ∃ j ≠ i, eval x (pderiv j (homogeneousComponent (d+1) F)) ≠ 0 := by
  let H := homogeneousComponent (d+1) F
  have smooth := (mem_parameterOpen_iff k m d F deg).1 good
  have hom : H.IsHomogeneous (d+1) := homogeneousComponent_mem ..
  by_contra! all
  have euler : ∑ j, x j * eval x (pderiv j H) = 0 := by
    simpa only [map_sum,map_mul,eval_X,map_nsmul,onBoundary,nsmul_zero,H] using congrArg (eval x) hom.sum_X_mul_pderiv
  rw [Finset.sum_eq_single i (fun j _ ne ↦ by rw [all j ne,mul_zero]) (by simp)] at euler
  have sing : x ∈ singularCone H := ⟨onBoundary,fun j ↦ by
    obtain rfl | ne := eq_or_ne j i
    · exact (mul_eq_zero.mp euler).resolve_left pivot
    · exact all j ne⟩
  have zero : x = 0 := smooth sing
  exact pivot (congrFun zero i)

/-- The rational phase on the complement of the hyperplane at infinity is
its actual homogeneous numerator divided by the `d`th power of `z`. -/
theorem boundaryPhaseFraction {K : Type} [Field K] {n d : ℕ} (F : Poly K n)
    (degree : F.totalDegree ≤ d) (z : K) (nz : z ≠ 0) (x : Vec K n) :
    eval (z⁻¹ • x) F = eval (Fin.cons z x) (homogenized F d) / z^d := by
  have scale : Fin.cons z x = z • Fin.cons (1 : K) (z⁻¹ • x) := by
    ext i
    cases i using Fin.cases <;> simp [Pi.smul_apply,smul_eq_mul,nz]
  apply (eq_div_iff (pow_ne_zero _ nz)).2
  rw [scale,(homogenized_homogeneous F d).eval_smul,homogenized_atOne F degree,mul_comm]

/-- Transversality for the homogenized numerator itself, with the two
coordinates at the pivot and the boundary parameter kept fixed. -/
theorem transverseHomogenizedDirection (k : Type) [Field k] (m d : ℕ)
    {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    (F : Poly K (m+1)) (deg : F.totalDegree ≤ d+1)
    (good : Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom)
      (IsLocalRing.closedPoint K) ∈ parameterOpen k m d)
    (x : Vec K (m+1)) (i : Fin (m+1)) (pivot : x i ≠ 0)
    (van : eval (Fin.cons 0 x) (homogenized F (d+1)) = 0) :
    ∃ j ≠ i, eval (Fin.cons 0 x) (pderiv j.succ (homogenized F (d+1))) ≠ 0 := by
  rw [homogenized_atZero] at van
  obtain ⟨j,ne,unit⟩ := transverseBoundaryDirection k m d F deg good x i pivot van
  refine ⟨j,ne,?_⟩
  have top : firstChart 0 (homogenized F (d+1)) = homogeneousComponent (d+1) F :=
    MvPolynomial.funext (fun y ↦ (firstChart_eval ..).trans (homogenized_atZero ..))
  have chain : pderiv j (firstChart 0 (homogenized F (d+1))) =
      firstChart 0 (pderiv j.succ (homogenized F (d+1))) := by
    rw [firstChart,pderiv_aeval,Fin.sum_univ_succ]
    simp [pderiv_X,Pi.single_apply]
  rwa [← firstChart_eval,← chain,top]

section Transverse
variable {R : Type*} [CommRing R]

/-- The equations `P(x) = t` and `v · ∂P/∂x = 1` give an étale chart
over the ring containing the new coordinate `t` and all unchanged
coordinates. No hypothesis on the leading coefficient of `P` is needed. -/
theorem transverseGraphEtale (P : Poly R 2) (t : R) (independent : pderiv 1 P = 0) :
    let g : Fin 2 → Poly R 2 := ![P-C t, X 1*pderiv 0 P-1]
    Algebra.Etale R (Poly R 2 ⧸ Ideal.span (Set.range g)) := by
  classical
  intro g
  let J := Ideal.span (Set.range g)
  let π := Ideal.Quotient.mk J
  have rel : π (X 1*pderiv 0 P-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (show X 1*pderiv 0 P-1 ∈ Set.range g from ⟨1,rfl⟩))
  have unit : IsUnit (π (pderiv 0 P)) := by
    rw [map_sub,map_one,map_mul,sub_eq_zero] at rel
    exact IsUnit.of_mul_eq_one_right _ rel
  let E := Algebra.PreSubmersivePresentation.naive (v := g) id Function.injective_id
  have jac : E.jacobiMatrix.det = (pderiv 0 P)^2 := by
    have mixed : pderiv 1 (pderiv 0 P) = 0 := by rw [pderiv_comm,independent,map_zero]
    simp [E,Matrix.det_fin_two,Algebra.PreSubmersivePresentation.jacobiMatrix_naive,g,
      pderiv_X,independent,mixed,pow_two]
  have std : Algebra.IsStandardSmoothOfRelativeDimension 0 R (Poly R 2 ⧸ J) :=
    Algebra.SubmersivePresentation.isStandardSmoothOfRelativeDimension
      { __ := E
        jacobian_isUnit := by
          rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,jac]
          exact (map_pow π _ (2 : ℕ)).symm ▸ unit.pow 2 } (by simp [Algebra.Presentation.dimension])
  exact Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr std
end Transverse

end DimensionGrowth.WeilDeformation
