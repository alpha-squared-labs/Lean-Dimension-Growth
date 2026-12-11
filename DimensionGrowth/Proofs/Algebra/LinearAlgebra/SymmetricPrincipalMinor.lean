/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A symmetric matrix of rank r has a nonsingular principal submatrix
on r original coordinates, over the original field. -/

public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

theorem symmetric_principalMinor {k : Type} [Field k] {n : ℕ} (M : Mat k n) (sym : M.IsSymm)
    (r : ℕ) (rank : M.rank=r) :
    ∃ q : Fin r ↪ Fin n, IsUnit (M.submatrix q q) := by
  obtain ⟨κ,c,hc,span,ind⟩ := exists_linearIndependent' k M.col
  let : Finite κ := Finite.of_injective c hc
  let : Fintype κ := Fintype.ofFinite κ
  have card : Fintype.card κ = r := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp ind,Set.finrank,span,finrank_span_range_col,rank]
  let e := (Fintype.equivFinOfCardEq card).symm
  let q : Fin r ↪ Fin n := e.toEmbedding.trans ⟨c,hc⟩
  let T := M.submatrix id q
  have inj : Function.Injective T.mulVec := Matrix.mulVec_injective_iff.mpr (ind.comp e e.injective)
  let l (a : Vec k r) : Vec k n →ₗ[k] k := ∑ i,a i • LinearMap.proj (q i)
  have value (a : Vec k r) (i : Fin n) : l a (M.col i)=(T *ᵥ a) i := by
    change (∑ j,a j • LinearMap.proj (R:=k) (φ:=fun _ : Fin n ↦ k) (q j)) (M.col i)=_
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_comm ..).trans (congrArg (·*a j) (sym.apply i (q j)))
  refine ⟨q,Matrix.mulVec_injective_iff_isUnit.mp ?_⟩
  intro x y equal
  let f := l x-l y
  have ker : Submodule.span k (Set.range M.col)≤f.ker := by
    rw [←span,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    change l x (M.col (q j))-l y (M.col (q j))=0
    rw [value,value]
    exact sub_eq_zero.mpr (congrFun equal j)
  apply inj
  funext i
  have hit := ker (Submodule.subset_span (Set.mem_range_self i))
  change l x (M.col i)-l y (M.col i)=0 at hit
  rwa [value,value,sub_eq_zero] at hit

end DimensionGrowth
