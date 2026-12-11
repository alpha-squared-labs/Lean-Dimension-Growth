/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Scalar matrix products in the exceptional determinant incidence.
For singular displacement both products must vanish. Invertible
displacement leaves at most the scalar line in frequency space. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

def determinantScalarProducts (H : Mat k 3) : Submodule k (Mat k 3) :=
  (k ∙ (1 : Mat k 3)).comap (LinearMap.mulRight k H) ⊓
    (k ∙ (1 : Mat k 3)).comap (LinearMap.mulLeft k H)

theorem determinantScalarProducts_of_invertible (A H : Mat k 3) (invert : H.det≠0)
    (scalar : ∃ c : k, A*H=c • (1 : Mat k 3)) : A∈determinantScalarProducts H := by
  obtain ⟨c,eq⟩ := scalar
  have unit := (Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr invert)
  refine ⟨Submodule.mem_span_singleton.mpr ⟨c,eq.symm⟩,Submodule.mem_span_singleton.mpr ⟨c,?_⟩⟩
  change c • (1 : Mat k 3)=H*A
  apply unit.mul_left_inj.mp
  rw [Matrix.mul_assoc,eq,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]

theorem determinantScalarProducts_finrank (H : Mat k 3) :
    (H.det=0 → finrank k (determinantScalarProducts H)=(3-H.rank)^2) ∧
    (H.det≠0 → finrank k (determinantScalarProducts H)≤1) := by
  constructor
  · intro singular
    have scalar (M : Mat k 3) (mem : M∈k ∙ (1 : Mat k 3)) (det : M.det=0) : M=0 := by
      obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp mem
      have atDet := congrArg Matrix.det eq
      have c0 : c=0 := by simpa [Matrix.det_smul,det] using atDet
      rw [←eq,c0,zero_smul]
    have flat : determinantScalarProducts H=matrixTwoSidedAnnihilator H := by
      ext M
      rw [mem_matrixTwoSidedAnnihilator]
      change (M*H∈k ∙ (1 : Mat k 3) ∧ H*M∈k ∙ (1 : Mat k 3)) ↔ (M*H=0 ∧ H*M=0)
      constructor
      · rintro ⟨a,b⟩
        exact ⟨scalar _ a (by rw [det_mul,singular,mul_zero]),scalar _ b (by rw [det_mul,singular,zero_mul])⟩
      · rintro ⟨a,b⟩
        rw [a,b]
        exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
    rw [flat,matrixTwoSidedAnnihilator_finrank]
  · intro invert
    let m := LinearMap.mulRight k H
    have inj : Function.Injective m := ((Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr invert)).mul_left_injective
    have sub : (determinantScalarProducts H).map m≤k ∙ (1 : Mat k 3) := by
      rintro _ ⟨A,hA,rfl⟩
      exact hA.1
    exact (Submodule.equivMapOfInjective m inj _).finrank_eq.le.trans
      ((Submodule.finrank_mono sub).trans_eq (finrank_span_singleton (one_ne_zero : (1 : Mat k 3)≠0)))

theorem determinantSection_rankOneDisplacements [Infinite k] (U : Vec k 8 →ₗ[k] Mat k 3)
    (inj : Function.Injective U) (N : Mat k 3) (nz : N≠0) (orth : ∀ h, (N*U h).trace=0) :
    dimAtMost {h : Vec k 8 | (U h).rank≤1} 4 := by
  obtain ⟨R,left⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  apply dimAtMost_subset _ (determinantRankOne_traceImage_dimension N nz R)
  exact fun h rk ↦ ⟨U h,⟨rk,orth h⟩,DFunLike.congr_fun left h⟩

private theorem scalarTest (M : Mat k 3) :
    M∈k ∙ (1 : Mat k 3) ↔ M-(M 0 0) • (1 : Mat k 3)=0 := by
  rw [sub_eq_zero]
  constructor
  · rintro member
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp member
    simp
  · intro eq
    exact Submodule.mem_span_singleton.mpr ⟨_,eq.symm⟩

theorem determinantScalarProducts_complexity (n : ℕ) : ∃ b, ∀ (k : Type) [Field k]
    (A H : Vec k n →ₗ[k] Mat k 3), complexity {z : Vec k n | A z∈determinantScalarProducts (H z)} b := by
  obtain ⟨s,zeros⟩ := determinantFrame_rankLtComplexity n 1 2
  refine ⟨s+s+s*s,?_⟩
  intro k _ A H
  have scalar (A H : Vec k n →ₗ[k] Mat k 3) : complexity {z | A z*H z∈k ∙ (1 : Mat k 3)} s := by
    let P := determinantLinearMatrix A*determinantLinearMatrix H
    let D := P-(P 0 0) • (1 : Mat (Poly k n) 3)
    have val (z : Vec k n) : D.map (eval z)=A z*H z-((A z*H z) 0 0) • (1 : Mat k 3) := by
      have pval : P.map (eval z)=A z*H z := (determinantFrame_matrixProduct _ _ z).trans (by rw [determinantLinearMatrix_eval,determinantLinearMatrix_eval])
      have ent (i j : Fin 3) : eval z (P i j)=(A z*H z) i j := congrFun (congrFun pval i) j
      ext i j
      by_cases eq : i=j
      · subst j
        simp [D,Matrix.map_apply,ent]
      · simp [D,Matrix.map_apply,ent,Matrix.one_apply_ne eq]
    have pdeg (i j : Fin 3) : (P i j).totalDegree≤2 :=
      determinantFrame_productDegree _ _ (determinantLinearMatrix_degree A) (determinantLinearMatrix_degree H) i j
    have deg (i j : Fin 3) : (D i j).totalDegree≤2 := by
      by_cases eq : i=j
      · subst j
        simpa only [D,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using
          (totalDegree_sub ..).trans (max_le (pdeg i i) (pdeg 0 0))
      · simpa only [D,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne eq,smul_zero,sub_zero] using pdeg i j
    simpa only [val,determinantFrame_rankLtOne,←scalarTest] using zeros k D deg
  exact (scalar A H).inter (scalar H A)

end DimensionGrowth
