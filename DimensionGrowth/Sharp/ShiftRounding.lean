/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RationalLattice
import Mathlib.NumberTheory.NumberField.House

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.ScalarLattice
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ScalarLattice. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpCongruence

theorem nearest (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1:ℝ), ∀ x : K, ∃ z : 𝓞 K, ∀ v : InfinitePlace K, v (x - z) ≤ c := by
  classical
  let b := fieldIntegralBasis K
  let S (v : InfinitePlace K) := ∑ i, v (b i)
  have hS (v) : 0 ≤ S v := Finset.sum_nonneg fun _ _ ↦ apply_nonneg ..
  let c := 1 + ∑ v, S v
  have maxS (v) : S v ≤ c := (Finset.single_le_sum (fun w _ ↦ hS w) (Finset.mem_univ v)).trans
    (le_add_of_nonneg_left zero_le_one)
  refine ⟨c, le_add_of_nonneg_right (Finset.sum_nonneg (fun v _ ↦ hS v)), ?_⟩
  intro x
  let a := b.repr x
  let y := ∑ i, (⌊a i⌋:K)*b i
  have hy : IsIntegral ℤ y := by
    apply (integralClosure ℤ K).sum_mem
    intro i _
    exact (isIntegral_intCast _).mul (fieldIntegralBasis_integral K i)
  refine ⟨⟨y,hy⟩,fun v ↦ ?_⟩
  let r i : ℚ := a i - ⌊a i⌋
  have eq : x - y = ∑ i, (r i:K)*b i := by
    have e : (∑ i, (a i:K)*b i) = x := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (b.sum_repr x)
      change (a i:K)*b i = a i • b i
      rw [Algebra.smul_def,show algebraMap ℚ K (a i) = (a i : K) by simpa using map_ratCast (algebraMap ℚ K) (a i)]
    simp only [r,Rat.cast_sub,Rat.cast_intCast,sub_mul,Finset.sum_sub_distrib,e,y]
  change v (x - y) ≤ c
  rw [eq]
  apply le_trans (v.val.sum_le ..)
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (maxS v)
  rw [map_mul]
  apply mul_le_of_le_one_left (apply_nonneg ..)
  change v ((r i : ℚ) : K) ≤ 1
  rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real, Real.norm_eq_abs]
  have nonneg : (0:ℚ) ≤ r i := sub_nonneg.mpr (Int.floor_le _)
  have small : r i ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
  rw [abs_of_nonneg (by exact_mod_cast nonneg : (0:ℝ) ≤ (r i:ℝ))]
  exact_mod_cast small

end DimensionGrowth.SharpCongruence
