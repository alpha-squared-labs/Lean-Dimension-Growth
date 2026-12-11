/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearBaseComponents
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! A pair of distinct intersecting base lines supplies the binary
product in the plane they span. Together with the finite component
decomposition this is the last incidence case in the count for a maximal linear singular component. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k] {f : ℕ}

omit [CharZero k] in
private theorem twoLineCoordinates (U V : Submodule k (Vec k 4)) (du : finrank k U=2)
    (dv : finrank k V=2) (ne : U≠V) (meet : U⊓V≠⊥) :
    ∃ L : Vec k 3 →ₗ[k] Vec k 4, Function.Injective L ∧
      (∀ z, z 0=0 → L z∈V) ∧ (∀ z, z 1=0 → L z∈U) := by
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot meet
  obtain ⟨u,hu,uv⟩ := not_le_iff_exists_mem_notMem.mp (show ¬U≤V from fun h ↦ ne
    (Submodule.eq_of_le_of_finrank_eq h (du.trans dv.symm)))
  obtain ⟨v,hv,vu⟩ := not_le_iff_exists_mem_notMem.mp (show ¬V≤U from fun h ↦ ne
    (Submodule.eq_of_le_of_finrank_eq h (dv.trans du.symm)).symm)
  let vec : Fin 3 → Vec k 4 := ![u,v,w]
  have ind : LinearIndependent k vec := by
    apply linearIndependent_finCons.mpr
    constructor
    · apply linearIndependent_finCons.mpr
      refine ⟨linearIndependent_unique_iff.mpr nw,fun h ↦ vu ?_⟩
      apply Submodule.span_le.mpr (show Set.range ![w] ⊆ (U:Set _) from ?_) h
      rintro _ ⟨i,rfl⟩
      fin_cases i
      exact hw.1
    · intro h
      apply uv
      apply Submodule.span_le.mpr (show Set.range ![v,w] ⊆ (V:Set _) from ?_) h
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact hv
      · exact hw.2
  let L := Fintype.linearCombination k vec
  have val (z : Vec k 3) : L z=z 0 • u+z 1 • v+z 2 • w := by
    simp [L,Fintype.linearCombination_apply,vec,Fin.sum_univ_three,add_assoc]
  refine ⟨L,ind.fintypeLinearCombination_injective,fun z h ↦ ?_,fun z h ↦ ?_⟩
  · rw [val,h,zero_smul,zero_add]
    exact V.add_mem (V.smul_mem _ hv) (V.smul_mem _ hw.2)
  · rw [val,h,zero_smul,add_zero]
    exact U.add_mem (U.smul_mem _ hu) (U.smul_mem _ hw.1)

/-- The scheme-theoretic restriction of every output to the span of
two distinct intersecting lines is a multiple of the same reduced
rank-two conic, including when all the restrictions are zero. -/
theorem quaternaryBase_intersectingLines (M : NormalForms k 4 f) (U V : Submodule k (Vec k 4))
    (du : finrank k U=2) (dv : finrank k V=2) (ne : U≠V) (meet : U⊓V≠⊥)
    (bu : linearPoints U⊆M.base) (bv : linearPoints V⊆M.base) : M.vanishesOnPlaneConic 2 := by
  obtain ⟨L,inj,onV,onU⟩ := twoLineCoordinates U V du dv ne meet
  let A : Mat k 3 := !![0,1,0;1,0,0;0,0,0]
  have sym : A.IsSymm := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  let s : Fin 2 → Fin 3 := ![0,1]
  have det : (A.submatrix s s).det≠0 := by
    rw [det_fin_two]
    change (0:k)*0-1*1≠0
    norm_num
  have rank : 2≤A.rank := by simpa only [rank_of_det_ne_zero det,Fintype.card_fin] using A.rank_submatrix_le s s
  refine ⟨L,A,inj,sym,rank,fun i ↦ ?_⟩
  let Q := linearPullback L (M.outputs i)
  let H := quadricHessian k 3 Q
  have diag (z : Vec k 3) : quad H z = 2*eval z Q := (quadricHessian_spec (homogeneous_linearPullback L (M.quadratic i))).2.2 z
  have zero (z : Vec k 3) (on : z 0=0 ∨ z 1=0) : quad H z=0 := by
    have kill := on.elim (fun h ↦ quaternaryBaseLine_values M V bv (L z) (onV z h))
      (fun h ↦ quaternaryBaseLine_values M U bu (L z) (onU z h))
    rw [diag,show eval z Q=0 from (eval_linearPullback L z _).trans (congrFun kill i),mul_zero]
  have a := zero ![1,0,0] (Or.inr rfl)
  have b := zero ![0,1,0] (Or.inl rfl)
  have c := zero ![0,0,1] (Or.inl rfl)
  have ac := zero ![1,0,1] (Or.inr rfl)
  have bc := zero ![0,1,1] (Or.inl rfl)
  refine ⟨(H 0 1+H 1 0)/4,fun z ↦ ?_⟩
  have eq := diag z
  change _ = 2*eval z (linearPullback L (M.outputs i)) at eq
  rw [eval_linearPullback] at eq
  simp [quad,dot,mulVec,dotProduct,Fin.sum_univ_three,A] at a b c ac bc eq ⊢
  linear_combination -eq/2 + (z 0^2-z 0*z 2)*a/2 + (z 1^2-z 1*z 2)*b/2 +
    (z 2^2-z 0*z 2-z 1*z 2)*c/2 + z 0*z 2*ac/2 + z 1*z 2*bc/2

end DimensionGrowth
