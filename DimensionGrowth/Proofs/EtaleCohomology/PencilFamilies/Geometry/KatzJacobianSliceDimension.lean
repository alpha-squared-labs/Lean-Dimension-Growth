/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonJacobianCharts
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Passing from Katz's affine Jacobian cone to its normalized coordinate slices. -/

public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.Katz
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ}

/-- The slice xⱼ=1 of a geometric cone loses at least one dimension, including
when the cone or its normalized slice is empty. -/
theorem normalizedCone_dimension (S : Set (Vec k n)) (j : Fin n)
    (hom : (vanishingIdeal k S).IsHomogeneous (homogeneousSubmodule (Fin n) k)) :
    affineDim (S ∩ {x | x j = 1}) + 1 ≤ affineDim S := by
  let I := vanishingIdeal k S
  let J := vanishingIdeal k (S ∩ {x | x j = 1})
  let g : Poly k n := X j - 1
  have rad : I.radical = I := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    exact (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le S)).antisymm (le_vanishingIdeal_zeroLocus _)
  have regular : Ideal.Quotient.mk I g ∈ nonZeroDivisors _ := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro y hy
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem] at hy
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← rad,← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
    intro P hp
    apply (hp.isPrime.mem_or_mem (hp.le hy)).resolve_left
    intro member
    have c := homogeneousComponent_mem_of_mem (homogeneous_minimal_prime hom hp) member 0
    have unit : IsUnit (homogeneousComponent 0 g) := by
      rw [homogeneousComponent_zero]
      simp [g,coeff_X]
    exact hp.isPrime.ne_top (P.eq_top_of_isUnit_mem c unit)
  let ρ := Ideal.Quotient.factor (vanishingIdeal_anti_mono (k := k) (Set.inter_subset_left (s := S) (t := {x | x j = 1})))
  apply ringKrullDim_succ_le_of_surjective ρ (Ideal.Quotient.factor_surjective _) regular
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro x hx
  change eval x (X j-1 : Poly k n) = 0
  simpa using sub_eq_zero.mpr (show x j = 1 from hx.2)

/-- Rank defect on a normalized chart is contained in the normalized rank
defect of the homogeneous system, by Euler's identity in every characteristic. -/
theorem normalizedJacobian_dimension (gs : Fin r → Poly k n) {ds : Fin r → ℕ}
    (hom : ∀ i, (gs i).IsHomogeneous (ds i+1)) (j : Fin n) :
    affineDim (singularCI (Fin.snoc gs (X j-1))) + 1 ≤ affineDim (singularCI gs) := by
  apply le_trans _ (normalizedCone_dimension (singularCI gs) j (singularCI_vanishingIdeal_homogeneous hom))
  apply add_le_add_left (affineDim_mono ?_) 1
  intro x hx
  have on := hx.1
  have fixed : ∀ i, eval x (gs i) = 0 := fun i ↦ by simpa using on (Fin.castSucc i)
  have one : x j = 1 := sub_eq_zero.mp (by simpa using on (Fin.last r))
  refine ⟨⟨fixed,?_⟩,one⟩
  by_contra! full
  have rank : (jacobian gs x).rank = r := le_antisymm (by simpa using (jacobian gs x).rank_le_card_height) full
  have ind : LinearIndependent k (jacobian gs x).row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Matrix.finrank_span_range_row,rank,Fintype.card_fin]
  have all := Marmon.normalizedSlice_independentRows_of_independent hom j x on ind
  exact hx.2.ne (by simpa using all.rank_matrix)

end DimensionGrowth.Katz
