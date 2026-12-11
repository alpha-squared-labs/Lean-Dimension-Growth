/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryEndpointStrata
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
import Mathlib.LinearAlgebra.Matrix.Rank

/-! An arbitrary independent system of five ternary quadrics is a
surjective linear projection of the full Veronese square with a
one-dimensional kernel, over its own field. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem fiveTernary_projectionCentre {k : Type} [Field k] (M : NormalForms k 3 5) :
    ∃ (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6), Function.Surjective L ∧ c≠0 ∧
      L.ker=k ∙ c ∧ ∀ x, L (sixTernarySquare x)=M.mapValue x := by
  let Q := squareNormalForms k
  let E := sixQuadricsEquiv Q
  let P (i : Fin 5) : homogeneousSubmodule (Fin 3) k 2 := ⟨M.outputs i,M.quadratic i⟩
  let A : Matrix (Fin 5) (Fin 6) k := Matrix.of fun i ↦ E.symm (P i)
  have indep : LinearIndependent k A.row := by
    refine Fintype.linearIndependent_iff.mpr fun a van i ↦ Fintype.linearIndependent_iff.mp M.independent a ?_ i
    have h := congrArg (fun z : Vec k 6 ↦ (E z).val) van
    simpa only [Fintype.linearCombination_apply,map_sum,map_smul,show ∀ i,A.row i=E.symm (P i) from fun _ ↦ rfl,
      E.apply_symm_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_zero,ZeroMemClass.coe_zero,P] using h
  let L := A.mulVecLin
  have onto : Function.Surjective L := indep.mulVec_surjective
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have one : finrank k L.ker=1 := by omega
  obtain ⟨c,nc,gen⟩ := finrank_eq_one_iff'.mp one
  have nonzero : (c.val : Vec k 6)≠0 := fun z ↦ nc (Subtype.ext z)
  have kernel : L.ker=k ∙ c.val := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).2 c.property)
    intro w hw
    obtain ⟨a,eq⟩ := gen ⟨w,hw⟩
    exact Submodule.mem_span_singleton.mpr ⟨a,congrArg Subtype.val eq⟩
  refine ⟨L,c.val,onto,nonzero,kernel,fun x ↦ funext fun i ↦ ?_⟩
  have val := combination_eval Q (E.symm (P i)) x
  rw [show sixQuadricsEquiv Q (E.symm (P i))=P i from E.apply_symm_apply _] at val
  have sq : Q.mapValue x=sixTernarySquare x := funext fun j ↦ square_eval x j
  rw [sq] at val
  exact val.symm

end DimensionGrowth
