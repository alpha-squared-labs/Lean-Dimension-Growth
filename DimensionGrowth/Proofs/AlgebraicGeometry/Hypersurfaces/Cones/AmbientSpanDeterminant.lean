/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionRankOne
import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantLevelFourWitness
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Algebra.MvPolynomial.Funext

/-! The last geometric step of the classification for a spanning singular component, in the original space,
including vertex coordinates. A rank-one trace normal forces every
prime singular set into one of two proper linear subspaces. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The first polar of a linear determinant presentation. No assumption
on the rank of the presentation or the point is needed. -/
theorem linearDeterminant_polar [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Mat k 3) (value : ∀ x, eval x F=(L x).det) (x y : Vec k n) :
    eval x (polar F y)=((L x).adjugate*L y).trace := by
  have odd : eval (y-x) F = -eval (x-y) F := by
    rw [←neg_sub x y]
    simpa [pow_succ] using hom.eval_smul (-1:k) (x-y)
  have pol := cubic_evenDifference hom y x
  rw [add_comm y x,odd,value,value,value,L.map_add,L.map_sub] at pol
  have tr := determinantField_tracePolarization (L x) (L y)
  apply mul_left_cancel₀ (by norm_num : (2:k)≠0)
  linear_combination -tr-pol

/-- The effective rank of the cubic is bounded by the number of
independent entries in its presenting linear matrix. -/
theorem linearDeterminant_effective [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Mat k 3) (value : ∀ x, eval x F=(L x).det) :
    effective F≤finrank k L.range := by
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  have incl : L.ker≤D.ker := by
    intro v hv
    change polar F v=0
    apply MvPolynomial.funext
    intro x
    rw [linearDeterminant_polar hom L value,show L v=0 from hv,mul_zero,trace_zero,map_zero]
  have bound : finrank k L.ker≤finrank k D.ker := Submodule.finrank_mono incl
  have dim := L.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dim
  have rk : effective F+finrank k D.ker=n := (vertex_kernel_rank F).2
  have rankBound (a b c d : ℕ) (h : a+b=n) (j : c+d=n) (le : d≤b) : a≤c := by omega
  exact rankBound _ _ _ _ rk dim bound

private theorem rankOneTrace_zeroProduct (N M : Mat k 3) (rankN : N.rank=1)
    (rankM : M.rank≤1) (orth : (N*M).trace=0) : N*M=0 ∨ M*N=0 := by
  obtain ⟨_,u,v,_,rfl⟩ := determinantRankOne_normalized N rankN.le
  obtain ⟨_,w,z,_,rfl⟩ := determinantRankOne_normalized M rankM
  rw [vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,smul_eq_mul] at orth
  rcases mul_eq_zero.mp orth with h|h
  · left
    rw [vecMulVec_mul_vecMulVec,h,zero_smul]
    ext i j
    simp [vecMulVec]
  · right
    rw [vecMulVec_mul_vecMulVec,dotProduct_comm z u,h,zero_smul]
    ext i j
    simp [vecMulVec]

/-- At a singular point of a rank-one-normal section its image is
killed on at least one side by the normal. This includes the rank-two
matrices which may be singular only after restricting the determinant. -/
theorem rankOneSection_singularZeroProduct [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (N : Mat k 3) (L : Vec k n →ₗ[k] Mat k 3) (rank : N.rank=1)
    (image : Set.range L={M | (N*M).trace=0}) (value : ∀ x, eval x F=(L x).det)
    {x : Vec k n} (sing : x∈singularCone F) : N*L x=0 ∨ L x*N=0 := by
  have nz : N≠0 := fun eq ↦ by simp [eq] at rank
  have on : L x∈{M | (N*M).trace=0} := image ▸ (Set.mem_range_self x : L x∈Set.range L)
  have ann (M : Mat k 3) (inH : (N*M).trace=0) : ((L x).adjugate*M).trace=0 := by
    obtain ⟨y,rfl⟩ := (show M∈Set.range L from image.symm ▸ inH)
    rw [←linearDeterminant_polar hom L value,eval_polar_eq_dot_gradient,
      show gradientAt F x=0 from funext sing.2]
    simp [dot]
  obtain ⟨c,adj⟩ := determinantField_traceNormal N _ nz ann
  by_cases zero : c=0
  · exact rankOneTrace_zeroProduct N (L x) rank ((determinantField_adjugateZero (L x)).mp
      (by simpa only [zero,zero_smul] using adj)) on
  · left
    have eq := adjugate_mul (L x)
    rw [adj,Matrix.smul_mul,←value,sing.1,zero_smul] at eq
    exact (smul_eq_zero.mp eq).resolve_left zero

/-- A rank-one trace section has no singular irreducible set spanning
the ambient space. The two alternatives are proper even in the
presence of extra vertex coordinates. -/
theorem spanningSingular_noRankOneSection [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {S : Set (Vec k n)} (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (sing : S⊆singularCone F) : ¬determinantSection F 1 := by
  rintro ⟨N,L,rank,image,value⟩
  have nz : N≠0 := fun eq ↦ by simp [eq] at rank
  obtain ⟨M,inside,det⟩ := ternaryTraceHyperplane_invertible N
  obtain ⟨x,hx⟩ := (show M∈Set.range L from image.symm ▸ inside)
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr det
  have leftNe : N*M≠0 := fun h ↦ nz (by
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ unit,zero_mul] using congrArg (· * M⁻¹) h)
  have rightNe : M*N≠0 := fun h ↦ nz (by
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ unit,mul_zero] using congrArg (M⁻¹ * ·) h)
  obtain ⟨i,ni⟩ := Function.ne_iff.mp leftNe
  obtain ⟨j,nj⟩ := Function.ne_iff.mp ni
  obtain ⟨a,na⟩ := Function.ne_iff.mp rightNe
  obtain ⟨b,nb⟩ := Function.ne_iff.mp na
  let entry (i j : Fin 3) : Dual k (Mat k 3) := Matrix.entryLinearMap k k i j
  let f := (entry i j).comp ((LinearMap.mulLeft k N).comp L)
  let g := (entry a b).comp ((LinearMap.mulRight k N).comp L)
  have genuine (l : Dual k (Vec k n)) (active : l x≠0) : functionalPolynomial l∉vanishingIdeal k S := by
    intro van
    have sub : Submodule.span k S≤l.ker := Submodule.span_le.mpr (fun y hy ↦
      (eval_functionalPolynomial l y).symm.trans (van y hy))
    exact active (sub (span ▸ Submodule.mem_top))
  have both : functionalPolynomial f*functionalPolynomial g∈vanishingIdeal k S := by
    intro y hy
    change eval y (functionalPolynomial f*functionalPolynomial g)=0
    rw [map_mul,eval_functionalPolynomial,eval_functionalPolynomial]
    rcases rankOneSection_singularZeroProduct hom N L rank image value (sing hy) with h|h
    · exact mul_eq_zero_of_left (show f y=0 from congrFun (congrFun h i) j) _
    · exact mul_eq_zero_of_right _ (show g y=0 from congrFun (congrFun h a) b)
  rcases prime.mem_or_mem both with h|h
  · exact genuine f (by change (N*L x) i j≠0; rwa [hx]) h
  · exact genuine g (by change (L x*N) a b≠0; rwa [hx]) h

/-- A proper image of dimension at least eight in a ternary matrix
space is the entire trace hyperplane for some nonzero normal. -/
theorem ternaryMatrixImage_traceHyperplane (L : Vec k n →ₗ[k] Mat k 3)
    (large : 8≤finrank k L.range) (proper : L.range≠⊤) :
    ∃ N : Mat k 3, N≠0 ∧ Set.range L={M | (N*M).trace=0} := by
  classical
  obtain ⟨φ,nonzero,van⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top proper.lt_top inferInstance
  have dim := Dual.finrank_ker_add_one_of_ne_zero nonzero
  have nine : finrank k (Mat k 3)=9 := by rw [Module.finrank_matrix]; simp
  have incl : L.range≤φ.ker := by
    intro M hM
    have mem : φ M∈L.range.map φ := ⟨M,hM,rfl⟩
    rw [van] at mem
    exact mem
  have eq : L.range=φ.ker := Submodule.eq_of_le_of_finrank_le incl (by omega)
  let N : Mat k 3 := Matrix.of fun i j ↦ φ (Matrix.single j i 1)
  have entry (i j : Fin 3) (a : k) : (N*Matrix.single i j a).trace=φ (Matrix.single i j a) := by
    rw [trace_mul_single,show Matrix.single i j a=a • Matrix.single i j (1:k) by simp [Matrix.smul_single],
      φ.map_smul]
    simp [N,mul_comm]
  have trace (M : Mat k 3) : (N*M).trace=φ M := by
    nth_rw 1 [M.matrix_eq_sum_single]
    simp only [Finset.mul_sum,trace_sum,entry]
    simpa only [map_sum] using (congrArg φ M.matrix_eq_sum_single).symm
  refine ⟨N,fun zero ↦ nonzero (LinearMap.ext fun M ↦ (trace M).symm.trans (by rw [zero,zero_mul,trace_zero]; rfl)),?_⟩
  ext M
  change M∈L.range ↔ (N*M).trace=0
  rw [eq,trace]
  rfl

/-- The entire recognition after a linear determinant presentation is
given. The image dimension handles arbitrary original vertex spaces. -/
theorem spanningSingular_linearDeterminant [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {S : Set (Vec k n)} (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (sing : S⊆singularCone F) (L : Vec k n →ₗ[k] Mat k 3) (value : ∀ x, eval x F=(L x).det) :
    effective F≤9 ∧ (8≤effective F → detHigh F) := by
  classical
  have rank := linearDeterminant_effective hom L value
  have nine : finrank k (Mat k 3)=9 := by rw [Module.finrank_matrix]; simp
  refine ⟨rank.trans ((Submodule.finrank_le L.range).trans_eq nine),fun high ↦ ?_⟩
  by_cases full : L.range=⊤
  · exact Or.inl ⟨L,LinearMap.range_eq_top.mp full,value⟩
  obtain ⟨N,nz,image⟩ := ternaryMatrixImage_traceHyperplane L (high.trans rank) full
  have nonzero : N.rank≠0 := fun zero ↦ nz (Matrix.mulVecLin_injective (by
    simpa using LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (N.finrank_range_mulVecLin.trans zero))))
  have notOne : N.rank≠1 := fun one ↦ spanningSingular_noRankOneSection hom prime span sing
    ⟨N,L,one,image,value⟩
  have cap := N.rank_le_width
  rcases (show N.rank=2 ∨ N.rank=3 by omega) with h|h
  · exact Or.inr (Or.inl ⟨N,L,h,image,value⟩)
  · exact Or.inr (Or.inr ⟨N,L,h,image,value⟩)

end DimensionGrowth
