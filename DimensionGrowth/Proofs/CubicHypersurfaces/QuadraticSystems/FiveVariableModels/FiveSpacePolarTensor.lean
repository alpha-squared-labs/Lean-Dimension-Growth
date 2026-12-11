/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceWeightFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests

/-! Recover the transverse bilinear form and the rank test of the quadric-span count in effective rank eight
from the normal flag and from the actual restricted Jacobian. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
theorem cubicMixedPolar_matrix (F : Poly k n) (z x y : Vec k n) :
    cubicMixedPolar F z x y = x ⬝ᵥ (quadricHessian k n (polar F z)) *ᵥ y := by
  let Q := polar F z
  have entry (i j) : quadricHessian k n Q i j = eval 0 (pderiv j (pderiv i Q)) := rfl
  change eval 0 (polar (polar Q x) y) = x ⬝ᵥ (quadricHessian k n Q) *ᵥ y
  simp only [polar,smul_eq_C_mul,map_sum,pderiv_C_mul,map_mul,eval_C,Finset.mul_sum,dotProduct,mulVec]
  change (∑ j, ∑ i, y j*(x i * eval 0 (pderiv j (pderiv i Q)))) = ∑ i, ∑ j, x i*(quadricHessian k n Q i j*y j)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [entry]; ring)

/-- On two tangential arguments the dependence of the cubic tensor on the
transverse direction is exactly through the defining covector of H. -/
theorem normalFlag_mixedPolar {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    {R : ℕ} (flag : normalFlag F A S H R) :
    ∃ (f : Vec k n →ₗ[k] k) (Q : Mat k n), LinearMap.ker f = H ∧ ∀ z x, x ∈ S → ∀ y ∈ S,
      cubicMixedPolar F z x y = (2*f z)*(x ⬝ᵥ Q *ᵥ y) := by
  obtain ⟨_,_,_,l,Q,_,sym,hH,gradient,_,_⟩ := flag
  let f := dotProductEquiv k (Fin n) l
  refine ⟨f,Q,?_,?_⟩
  · ext x
    change dot l x = 0 ↔ x ∈ (H : Set _)
    rw [hH]; rfl
  · intro z x hx y hy
    let M := quadricHessian k n (polar F z)
    have spec := quadricHessian_spec (cubicPolar_homogeneous hom z)
    have diagonal (v) (hv : v ∈ S) : v ⬝ᵥ M *ᵥ v = (2*f z)*(((1 : Mat k n) *ᵥ v) ⬝ᵥ Q *ᵥ ((1 : Mat k n) *ᵥ v)) := by
      rw [one_mulVec]
      change quad M v = _
      rw [spec.2.2]
      have val : eval v (polar F z) = quad Q v*f z := by
        simp only [polar,smul_eq_C_mul,map_sum,map_mul,eval_C,gradient v hv]
        change _ = quad Q v * ∑ i,l i*z i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ by ring)
      rw [val]; change 2*((v ⬝ᵥ Q *ᵥ v)*f z) = _; ring
    rw [cubicMixedPolar_matrix]
    simpa only [one_mulVec] using polarize_restricted_quadratic M spec.1 S 1 Q sym (2*f z) diagonal x hx y hy

omit [CharZero k] in
/-- The Jacobian in the definition of `polarTest` is the Gram matrix of
the three specified test vectors for the actual ambient cubic tensor. -/
theorem restrictedPolarJacobian (F : Poly k n) (z : Vec k n) (u : Fin 3 → Vec k n) :
    jacobian (fun i ↦ polar (restricted (polar F z) u) (Pi.single i 1)) 0 =
      Matrix.of (fun i j ↦ cubicMixedPolar F z (u i) (u j)) := by
  let L := ternaryFrameMap u
  have col (i : Fin 3) : L (Pi.single i 1) = u i := by
    funext j; simp [L,ternaryFrameMap,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  have axis (P : Poly k 3) (i : Fin 3) : polar P (Pi.single i 1) = pderiv i P := by
    simp only [polar,Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ext i j
  change eval 0 (pderiv j (polar (restricted (polar F z) u) (Pi.single i 1))) = _
  rw [← axis,restricted_eq_linearPullback,polar_linearPullback,polar_linearPullback,eval_linearPullback]
  change eval (L 0) (polar (polar (polar F z) (L (Pi.single i 1))) (L (Pi.single j 1))) = _
  rw [map_zero,col,col]; rfl

/-- A nonzero Jacobian on any three test vectors inside the kernel of
the polar covector forces rank at least three on every four-column frame
spanning that kernel, using the chosen transverse column. -/
theorem normalFlag_polarWitnessRank {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H D : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R)
    (sub : D ≤ S) (x : Fin 4 → Vec k n) (span : Submodule.span k (Set.range x) = D)
    {t z : Vec k n} (ht : t ∉ H) (hz : z ∉ H) (u : Fin 3 → Vec k n) (onD : ∀ i, u i ∈ D)
    (witness : (jacobian (fun i ↦ polar (restricted (polar F z) u) (Pi.single i 1)) 0).det ≠ 0) :
    3 ≤ (Matrix.of (fun i j ↦ cubicMixedPolar F t (x i) (x j))).rank := by
  classical
  obtain ⟨f,Q,ker,form⟩ := normalFlag_mixedPolar hom flag
  let P := Matrix.of x
  let U := Matrix.of u
  have gram {s : ℕ} (v : Fin s → Vec k n) (vS : ∀ i, v i ∈ S) (p : Vec k n) :
      Matrix.of (fun i j ↦ cubicMixedPolar F p (v i) (v j)) =
        (2*f p) • (Matrix.of v * (Q*(Matrix.of v)ᵀ)) := by
    ext i j
    exact form p (v i) (vS i) (v j) (vS j)
  have vD (i) : x i ∈ D := span ▸ Submodule.subset_span (Set.mem_range_self i)
  have nonzero (s : Vec k n) (hs : s ∉ H) : 2*f s ≠ 0 :=
    mul_ne_zero (by norm_num) (fun h ↦ hs (ker ▸ LinearMap.mem_ker.mpr h))
  have members (i) : u i ∈ Submodule.span k (Set.range x) := span ▸ onD i
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun k).mp (members i)
  let C := Matrix.of c
  have coordinates : U = C*P := by
    ext i j
    simpa [U,P,C,Matrix.mul_apply,Finset.sum_apply] using congrFun (hc i).symm j
  rw [restrictedPolarJacobian] at witness
  let J := Matrix.of fun i j ↦ cubicMixedPolar F z (u i) (u j)
  have full : J.rank = 3 := (Matrix.rank_of_isUnit (A := J)
    ((Matrix.isUnit_iff_isUnit_det J).mpr (isUnit_iff_ne_zero.mpr witness))).trans (Fintype.card_fin _)
  have scaled := gram u (fun i ↦ sub (onD i)) z
  change J = (2*f z) • (U*(Q*Uᵀ)) at scaled
  rw [scaled,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (nonzero z hz))] at full
  rw [gram x (fun i ↦ sub (vD i)) t,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (nonzero t ht))]
  have factor : U*(Q*Uᵀ) = C*(P*(Q*Pᵀ))*Cᵀ := by rw [coordinates,transpose_mul]; simp only [Matrix.mul_assoc]
  rw [factor] at full
  exact full.ge.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

end DimensionGrowth
