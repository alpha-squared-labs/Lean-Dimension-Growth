/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationContent
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Simultaneous archimedean interpolation for polynomial tuples of
bounded degree. The same subset of nodes works at all infinite places. -/

@[expose] public noncomputable section
open NumberField
namespace DimensionGrowth

def polynomialCoeffMax {K : Type} [Field K] [NumberField K] {m : ℕ}
    (v : InfinitePlace K) (g : Fin m → Polynomial K) (d : ℕ) : ℝ :=
  ⨆ j : Fin m × Fin (d+1), v ((g j.1).coeff j.2)

def polynomialValueMax {K : Type} [Field K] [NumberField K] {m : ℕ}
    (v : InfinitePlace K) (g : Fin m → Polynomial K) (t : ℤ) : ℝ :=
  ⨆ j, v ((g j).eval (t:K))

private theorem archimedean_interpolation_hit (K : Type) [Field K] [NumberField K]
    (s : Finset ℤ) (d : ℕ) (enough : d < s.card) (v : InfinitePlace K) :
    ∃ C ≥ (1:ℝ), ∀ m [NeZero m] (g : Fin m → Polynomial K), (∀ j, (g j).natDegree ≤ d) →
      ∃ t ∈ s, polynomialCoeffMax v g d ≤ C * polynomialValueMax v g t := by
  classical
  obtain ⟨f,inj,mem⟩ := specialization_subset_nodes s (d+1) enough
  obtain ⟨D,A,nD,identity⟩ := integerNodes_interpolate f inj
  let S := ∑ j, ∑ i, v (A j i : K)
  let den := v (D : K)
  have pos : 0 < den := v.pos_iff.mpr (Int.cast_ne_zero.mpr nD)
  refine ⟨max 1 (S/den),le_max_left ..,?_⟩
  intro m _ g deg
  obtain ⟨t,maxT⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ polynomialValueMax v g (f i))
  let B := polynomialValueMax v g (f t)
  have atNode (i j) : v ((g j).eval (f i:K)) ≤ B := (Finite.le_ciSup _ j).trans
    ((Finite.le_ciSup (fun l ↦ polynomialValueMax v g (f l)) i).trans_eq maxT.symm)
  have nonneg : 0 ≤ B := (apply_nonneg v _).trans (atNode t (Classical.arbitrary (Fin m)))
  refine ⟨f t,mem t,?_⟩
  apply ciSup_le
  rintro ⟨j,h⟩
  have scaled : den * v ((g j).coeff h) ≤ S*B := by
    rw [show den = v (D:K) from rfl,← map_mul,identity K (g j) (deg j) h]
    refine (v.val.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, v (A h i : K) * B := Finset.sum_le_sum fun i _ ↦ by
        rw [map_mul]; exact mul_le_mul_of_nonneg_left (atNode i j) (apply_nonneg ..)
      _ = (∑ i, v (A h i : K)) * B := (Finset.sum_mul ..).symm
      _ ≤ S*B := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun h ↦ ∑ i, v (A h i : K)) (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg ..)
          (Finset.mem_univ h)) nonneg
  calc
    _ ≤ (S/den)*B := by
      apply le_of_mul_le_mul_left (a := den) _ pos
      rwa [← mul_assoc,show den*(S/den) = S by field_simp]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) nonneg

theorem integerNodes_archimedean (K : Type) [Field K] [NumberField K] (T : Finset ℤ) (d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ m [NeZero m] (g : Fin m → Polynomial K), (∀ j, (g j).natDegree ≤ d) →
      ∃ s ⊆ T, T.card ≤ s.card + Fintype.card (InfinitePlace K)*d ∧
        ∀ t ∈ s, ∀ v : InfinitePlace K, polynomialCoeffMax v g d ≤ C * polynomialValueMax v g t := by
  classical
  let U := T.powerset.filter (fun u ↦ d < u.card)
  choose c one hit using fun (u : U) (v : InfinitePlace K) ↦
    archimedean_interpolation_hit K u.val d (Finset.mem_filter.mp u.property).2 v
  let C := 1 + ∑ u, ∑ v, c u v
  have cn (u v) : 0 ≤ c u v := zero_le_one.trans (one u v)
  have sn (u) : 0 ≤ ∑ v, c u v := Finset.sum_nonneg fun v _ ↦ cn u v
  have hc : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ sn u)
  have scale (u v) : c u v ≤ C := calc
    _ ≤ ∑ w, c u w := Finset.single_le_sum (fun w _ ↦ cn u w) (Finset.mem_univ v)
    _ ≤ ∑ a, ∑ w, c a w := Finset.single_le_sum (fun a _ ↦ sn a) (Finset.mem_univ u)
    _ ≤ C := le_add_of_nonneg_left zero_le_one
  refine ⟨C,hc,?_⟩
  intro m _ g deg
  let bad (v : InfinitePlace K) := T.filter (fun t ↦ C*polynomialValueMax v g t < polynomialCoeffMax v g d)
  have size (v : InfinitePlace K) : (bad v).card ≤ d := by
    by_contra! many
    let u : U := ⟨bad v,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),many⟩⟩
    obtain ⟨t,ht,bound⟩ := hit u v m g deg
    have nonneg : 0 ≤ polynomialValueMax v g t := Real.iSup_nonneg_of_nonnegHomClass v _
    exact (Finset.mem_filter.mp ht).2.not_ge (bound.trans (mul_le_mul_of_nonneg_right (scale u v) nonneg))
  let badSet := Finset.univ.biUnion bad
  have subset : badSet ⊆ T := by
    intro t ht
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp hv).1
  have bound : badSet.card ≤ Fintype.card (InfinitePlace K)*d :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun v _ ↦ size v)).trans_eq (by simp))
  refine ⟨T \ badSet,Finset.sdiff_subset,?_ ,?_⟩
  · have count := Finset.card_sdiff_add_card_eq_card subset
    omega
  · intro t ht v
    apply le_of_not_gt
    intro small
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_biUnion.mpr
      ⟨v,Finset.mem_univ _,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1,small⟩⟩)

end DimensionGrowth
