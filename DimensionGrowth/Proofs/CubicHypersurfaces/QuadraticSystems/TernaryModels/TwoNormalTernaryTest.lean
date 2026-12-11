/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalHyperplaneCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen
import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial tests on two original normals. In a nonzero minor
chart, project three fixed columns onto their common kernel. Clearing
the same minor in every entry gives a homogeneous test on all frames. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def normalPairRow (z : Vec k (2*n)) (i : Fin 2) : Vec k n →ₗ[k] k :=
  dotProductEquiv k _ (fun j ↦ z (finProdFinEquiv (i,j)))

def pairRowForm (i : Fin 2) (v : Vec k n) : Poly k (2*n) :=
  ∑ j, C (v j)*X (finProdFinEquiv (i,j))

private theorem rowForm_value (z : Vec k (2*n)) (i : Fin 2) (v : Vec k n) :
    eval z (pairRowForm i v) = normalPairRow z i v := by
  simp [pairRowForm,normalPairRow,dotProduct,mul_comm]

private theorem rowForm_homogeneous (i : Fin 2) (v : Vec k n) : (pairRowForm i v).IsHomogeneous 1 :=
  (homogeneousSubmodule _ k 1).sum_mem fun _ _ ↦ (isHomogeneous_X k _).C_mul _

def pairMinor (e f : Vec k n) : Poly k (2*n) :=
  pairRowForm 0 e * pairRowForm 1 f - pairRowForm 0 f * pairRowForm 1 e

theorem pairMinor_value (z : Vec k (2*n)) (e f : Vec k n) :
    eval z (pairMinor e f) = normalPairRow z 0 e * normalPairRow z 1 f -
      normalPairRow z 0 f * normalPairRow z 1 e := by
  simp only [pairMinor,map_sub,map_mul,rowForm_value]

private theorem pairMinor_homogeneous (e f : Vec k n) : (pairMinor e f).IsHomogeneous 2 :=
  ((rowForm_homogeneous 0 e).mul (rowForm_homogeneous 1 f)).sub
    ((rowForm_homogeneous 0 f).mul (rowForm_homogeneous 1 e))

def projectedPairColumn (e f v : Vec k n) (j : Fin n) : Poly k (2*n) :=
  C (v j)*pairMinor e f - C (e j)*pairMinor v f - C (f j)*pairMinor e v

private theorem projectedPairColumn_homogeneous (e f v : Vec k n) (j : Fin n) :
    (projectedPairColumn e f v j).IsHomogeneous 2 :=
  (((pairMinor_homogeneous e f).C_mul _).sub ((pairMinor_homogeneous v f).C_mul _)).sub
    ((pairMinor_homogeneous e v).C_mul _)

private def projectedPairValue (z : Vec k (2*n)) (e f v : Vec k n) : Vec k n :=
  eval z (pairMinor e f) • v - eval z (pairMinor v f) • e - eval z (pairMinor e v) • f

private theorem projectedPairColumn_value (z : Vec k (2*n)) (e f v : Vec k n) (j : Fin n) :
    eval z (projectedPairColumn e f v j) = projectedPairValue z e f v j := by
  simp [projectedPairColumn,projectedPairValue,mul_comm]

private theorem projectedPairValue_vanish (z : Vec k (2*n)) (e f v : Vec k n) (i : Fin 2) :
    normalPairRow z i (projectedPairValue z e f v) = 0 := by
  simp only [projectedPairValue,map_sub,map_smul,smul_eq_mul,pairMinor_value]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> ring

def pairTernaryTest (P : Poly k (3*n)) (A : Fin 3 → Vec k n) (e f : Vec k n) : Poly k (2*n) :=
  pairMinor e f * aeval (Fin.cons (pairMinor e f) (ternaryFrameEntries (fun i ↦ projectedPairColumn e f (A i))))
    (homogenized P P.totalDegree)

theorem pairTernaryTest_homogeneous (P : Poly k (3*n)) (A : Fin 3 → Vec k n) (e f : Vec k n) :
    (pairTernaryTest P A e f).IsHomogeneous (2 + P.totalDegree*2) := by
  apply (pairMinor_homogeneous e f).mul
  rw [Nat.mul_comm P.totalDegree 2]
  apply (homogenized_homogeneous ..).aeval
  intro i
  cases i using Fin.cases with
  | zero => exact pairMinor_homogeneous e f
  | succ j => exact projectedPairColumn_homogeneous e f _ _

private theorem pairTernaryTest_value (P : Poly k (3*n)) (A : Fin 3 → Vec k n) (e f : Vec k n)
    (z : Vec k (2*n)) (h : eval z (pairMinor e f) ≠ 0) :
    let a := eval z (pairMinor e f)
    let S i := a⁻¹ • projectedPairValue z e f (A i)
    eval z (pairTernaryTest P A e f) = a * (a^P.totalDegree * eval (ternaryFrameEntries S) P) := by
  dsimp only
  let a := eval z (pairMinor e f)
  let S i := a⁻¹ • projectedPairValue z e f (A i)
  let coords : Fin (3*n+1) → Poly k (2*n) :=
    Fin.cons (pairMinor e f) (ternaryFrameEntries (fun i ↦ projectedPairColumn e f (A i)))
  have values : (fun j ↦ eval z (coords j)) = a • Fin.cons 1 (ternaryFrameEntries S) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [coords,a]
    | succ j =>
      simp [coords,S,a,ternaryFrameEntries,projectedPairColumn_value,h]
  change eval z (pairMinor e f * aeval coords _) = _
  rw [map_mul]
  congr 1
  change aeval (R := k) z (aeval coords _) = _
  rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  change eval (fun j ↦ eval z (coords j)) _ = _
  rw [values,(homogenized_homogeneous ..).eval_smul,homogenized_atOne P le_rfl]

/-- Nonvanishing gives a smooth ternary section in both kernels. -/
theorem pairTernaryTest_smooth (F : Poly k n) (P : Poly k (3*n))
    (test : ∀ S : Fin 3 → Vec k n, eval (ternaryFrameEntries S) P ≠ 0 →
      ∀ u ∈ singularCone (restricted F S), u = 0) (A : Fin 3 → Vec k n) (e f : Vec k n)
    (z : Vec k (2*n)) (hit : eval z (pairTernaryTest P A e f) ≠ 0) :
    ∃ T : Vec k 3 →ₗ[k] Vec k n, (∀ i, LinearMap.range T ≤ (normalPairRow z i).ker) ∧
      ∀ u ∈ singularCone (linearPullback T F), u = 0 := by
  have product := hit
  rw [pairTernaryTest,map_mul] at product
  have nz := left_ne_zero_of_mul product
  rw [pairTernaryTest_value P A e f z nz] at hit
  let S i := (eval z (pairMinor e f))⁻¹ • projectedPairValue z e f (A i)
  have smooth := test S (right_ne_zero_of_mul (right_ne_zero_of_mul hit))
  rw [restricted_eq_linearPullback] at smooth
  refine ⟨ternaryFrameMap S,?_,smooth⟩
  rintro i _ ⟨u,rfl⟩
  have sum : ternaryFrameMap S u = ∑ j, u j • S j := by
    funext l; simp [ternaryFrameMap,mulVec,dotProduct,Finset.sum_apply,mul_comm]
  change normalPairRow z i _ = 0
  simp [sum,S,projectedPairValue_vanish]

/-- If the two rows already annihilate A, projecting A with a nonzero
minor recovers exactly the same ternary cubic. -/
theorem pairTernaryTest_nonzero_of_fixed (P : Poly k (3*n)) (A : Fin 3 → Vec k n)
    (good : eval (ternaryFrameEntries A) P ≠ 0) (e f : Vec k n) (z : Vec k (2*n))
    (nz : eval z (pairMinor e f) ≠ 0) (fixed : ∀ i j, normalPairRow z i (A j) = 0) :
    eval z (pairTernaryTest P A e f) ≠ 0 := by
  rw [pairTernaryTest_value P A e f z nz]
  apply mul_ne_zero nz (mul_ne_zero (pow_ne_zero _ nz) ?_)
  have same (i) : (eval z (pairMinor e f))⁻¹ • projectedPairValue z e f (A i) = A i := by
    have a : eval z (pairMinor (A i) f) = 0 := by simp [pairMinor_value,fixed]
    have b : eval z (pairMinor e (A i)) = 0 := by simp [pairMinor_value,fixed]
    simp [projectedPairValue,a,b,smul_smul,nz]
  simpa only [funext same] using good

end DimensionGrowth
