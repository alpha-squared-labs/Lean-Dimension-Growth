/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A homogeneous polynomial test for a smooth ternary cubic within the
common kernel of several ordered normals. Cramer's rule uses the same
pivot for all three columns, in the original coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {r n : ℕ}

@[expose] def normalFrameMatrix {R : Type} (z : Vec R (r*n)) : Matrix (Fin r) (Fin n) R :=
  Matrix.of fun i j ↦ z (finProdFinEquiv (i,j))

private def rowForm (v : Vec k n) (i : Fin r) : Poly k (r*n) :=
  ∑ j, C (v j) * X (finProdFinEquiv (i,j))

private theorem rowValue (v : Vec k n) (i : Fin r) (z : Vec k (r*n)) :
    eval z (rowForm v i) = (normalFrameMatrix z *ᵥ v) i := by
  simp [rowForm,normalFrameMatrix,mulVec,dotProduct,mul_comm]

private def framePivot (e : Fin r → Vec k n) : Matrix (Fin r) (Fin r) (Poly k (r*n)) :=
  Matrix.of fun i j ↦ rowForm (e j) i

private def pivotAt (e : Fin r → Vec k n) (z : Vec k (r*n)) : Mat k r :=
  Matrix.of fun i j ↦ (normalFrameMatrix z *ᵥ e j) i

private theorem pivotValue (e : Fin r → Vec k n) (z : Vec k (r*n)) :
    (framePivot e).map (eval z) = pivotAt e z := by
  ext i j
  exact rowValue ..

private theorem detValue (e : Fin r → Vec k n) (z : Vec k (r*n)) :
    eval z (framePivot e).det = (pivotAt e z).det := by rw [RingHom.map_det,RingHom.mapMatrix_apply,pivotValue]

private theorem cramerValue (e : Fin r → Vec k n) (v : Vec k n) (z : Vec k (r*n)) (j : Fin r) :
    eval z ((framePivot e).cramer (rowForm v) j) =
      (pivotAt e z).cramer (normalFrameMatrix z *ᵥ v) j := by
  rw [cramer_apply,cramer_apply,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_updateCol,pivotValue]
  congr 2
  exact funext fun i ↦ rowValue v i z

private theorem detHom {s : ℕ} (M : Matrix (Fin r) (Fin r) (Poly k s))
    (linear : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous r := by
  rw [det_apply]
  apply IsHomogeneous.sum
  intro σ _
  have prod : (∏ i, M (σ i) i).IsHomogeneous r := by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ : Fin r ↦ 1) (fun i _ ↦ linear (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using prod
  · simp [h]
    exact (homogeneousSubmodule _ k r).neg_mem prod

private theorem rowHom (v : Vec k n) (i : Fin r) : (rowForm v i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_C_mul_X ..

private theorem pivotHom (e : Fin r → Vec k n) : (framePivot e).det.IsHomogeneous r :=
  detHom _ fun i j ↦ rowHom (e j) i

private def projectedColumn (e : Fin r → Vec k n) (v : Vec k n) (l : Fin n) : Poly k (r*n) :=
  C (v l)*(framePivot e).det - ∑ j, C (e j l)*((framePivot e).cramer (rowForm v) j)

private theorem projectedHom (e : Fin r → Vec k n) (v : Vec k n) (l : Fin n) :
    (projectedColumn e v l).IsHomogeneous r := by
  apply ((pivotHom e).C_mul _).sub (IsHomogeneous.sum _ _ _ ?_)
  intro j _
  apply IsHomogeneous.C_mul
  rw [cramer_apply]
  apply detHom
  intro i j'
  rw [updateCol_apply]
  split <;> apply rowHom

private def projectedValue (e : Fin r → Vec k n) (z : Vec k (r*n)) (v : Vec k n) : Vec k n :=
  (pivotAt e z).det • v - ∑ j, ((pivotAt e z).cramer (normalFrameMatrix z *ᵥ v) j) • e j

private theorem projectedEval (e : Fin r → Vec k n) (v : Vec k n) (z : Vec k (r*n)) (l : Fin n) :
    eval z (projectedColumn e v l) = projectedValue e z v l := by
  simp [projectedColumn,projectedValue,detValue,cramerValue,Finset.sum_apply,mul_comm]

private theorem projectedKernel (e : Fin r → Vec k n) (z : Vec k (r*n)) (v : Vec k n) :
    normalFrameMatrix z *ᵥ projectedValue e z v = 0 := by
  let M := normalFrameMatrix z
  let J := pivotAt e z
  have h := mulVec_cramer J (M *ᵥ v)
  rw [projectedValue,mulVec_sub,mulVec_smul,mulVec_sum,sub_eq_zero]
  funext i
  simpa only [Finset.sum_apply,mulVec_smul,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
    pivotAt,Matrix.of_apply,J,M,mul_comm] using congrFun h.symm i

/-- The first factor cuts out the chosen invertible pivot. The homogenized
ternary certificate is evaluated on the three projected columns. -/
def normalFrameTernaryTest (P : Poly k (3*n)) (A : Fin 3 → Vec k n) (e : Fin r → Vec k n) :
    Poly k (r*n) :=
  (framePivot e).det * aeval (Fin.cons (framePivot e).det
    (ternaryFrameEntries (fun i ↦ projectedColumn e (A i)))) (homogenized P P.totalDegree)

theorem normalFrameTernaryTest_homogeneous (P : Poly k (3*n)) (A : Fin 3 → Vec k n) (e : Fin r → Vec k n) :
    (normalFrameTernaryTest P A e).IsHomogeneous (r+r*P.totalDegree) := by
  apply (pivotHom e).mul
  apply (homogenized_homogeneous ..).aeval
  intro i
  cases i using Fin.cases with
  | zero => exact pivotHom e
  | succ j => exact projectedHom e _ _

private theorem normalFrameTernary_value (P : Poly k (3*n)) (A : Fin 3 → Vec k n) (e : Fin r → Vec k n)
    (z : Vec k (r*n)) (nz : (pivotAt e z).det ≠ 0) :
    let d := (pivotAt e z).det
    let S i := d⁻¹ • projectedValue e z (A i)
    eval z (normalFrameTernaryTest P A e) = d*(d^P.totalDegree*eval (ternaryFrameEntries S) P) := by
  dsimp only
  let d := (pivotAt e z).det
  let S i := d⁻¹ • projectedValue e z (A i)
  let coords : Fin (3*n+1) → Poly k (r*n) := Fin.cons (framePivot e).det (ternaryFrameEntries (fun i ↦ projectedColumn e (A i)))
  have val : (fun j ↦ eval z (coords j)) = d • Fin.cons 1 (ternaryFrameEntries S) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [coords,d,detValue]
    | succ j => simp [coords,S,ternaryFrameEntries,projectedEval,d,nz]
  rw [normalFrameTernaryTest,map_mul,detValue]
  congr 1
  change aeval (R := k) z (aeval coords _) = _
  rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  change eval (fun j ↦ eval z (coords j)) _ = _
  rw [val,(homogenized_homogeneous ..).eval_smul,homogenized_atOne P le_rfl]

theorem normalFrameTernaryTest_smooth (F : Poly k n) (P : Poly k (3*n))
    (sufficesSmooth : ∀ S : Fin 3 → Vec k n, eval (ternaryFrameEntries S) P ≠ 0 →
      ∀ u ∈ singularCone (restricted F S), u = 0) (A : Fin 3 → Vec k n) (e : Fin r → Vec k n)
    (z : Vec k (r*n)) (hit : eval z (normalFrameTernaryTest P A e) ≠ 0) :
    ∃ T : Vec k 3 →ₗ[k] Vec k n, LinearMap.range T ≤ (normalFrameMatrix z).mulVecLin.ker ∧
      ∀ u ∈ singularCone (linearPullback T F), u = 0 := by
  have nz : (pivotAt e z).det ≠ 0 := by
    have h := hit
    rw [normalFrameTernaryTest,map_mul,detValue] at h
    exact left_ne_zero_of_mul h
  rw [normalFrameTernary_value P A e z nz] at hit
  let S i := (pivotAt e z).det⁻¹ • projectedValue e z (A i)
  have good := sufficesSmooth S (right_ne_zero_of_mul (right_ne_zero_of_mul hit))
  rw [restricted_eq_linearPullback] at good
  refine ⟨ternaryFrameMap S,?_,good⟩
  rintro _ ⟨u,rfl⟩
  have sum : ternaryFrameMap S u = ∑ j, u j • S j := by
    funext l; simp [ternaryFrameMap,mulVec,dotProduct,Finset.sum_apply,mul_comm]
  change normalFrameMatrix z *ᵥ ternaryFrameMap S u = 0
  simp [sum,S,mulVec_sum,mulVec_smul,projectedKernel]

/-- At a full rank frame already annihilating A, at least one of the
original-coordinate pivots detects the fixed smooth section. -/
theorem normalFrameTernaryTest_detects (P : Poly k (3*n)) (A : Fin 3 → Vec k n)
    (good : eval (ternaryFrameEntries A) P ≠ 0) (z : Vec k (r*n))
    (rank : LinearIndependent k (normalFrameMatrix z).row) (fixed : ∀ i, normalFrameMatrix z *ᵥ A i = 0) :
    ∃ c : Fin r → Fin n, eval z (normalFrameTernaryTest P A (fun j ↦ Pi.single (c j) 1)) ≠ 0 := by
  obtain ⟨c,nz⟩ := some_minor_ne_zero _ rank
  let e (i : Fin r) : Vec k n := Pi.single (c i) 1
  have eq : pivotAt e z = (normalFrameMatrix z).submatrix id c := by
    ext i j; simp [pivotAt,e]
  have nd : (pivotAt e z).det ≠ 0 := eq ▸ nz
  refine ⟨c,?_⟩
  rw [normalFrameTernary_value P A e z nd]
  have recover (i) : (pivotAt e z).det⁻¹ • projectedValue e z (A i) = A i := by
    simp [projectedValue,fixed,smul_smul,nd]
  simpa only [funext recover] using mul_ne_zero nd (mul_ne_zero (pow_ne_zero P.totalDegree nd) good)

end DimensionGrowth
