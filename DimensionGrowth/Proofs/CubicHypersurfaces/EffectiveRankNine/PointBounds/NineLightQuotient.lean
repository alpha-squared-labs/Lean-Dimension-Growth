/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineQuotientCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! In twelve original coordinates a light nine-variable quotient forces
a short vertex direction. The other affordable quotient frames are
counted by omitting a linear variable. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A monomial of an integral cubic avoids its least-weight coordinate.
The second weight in increasing order is therefore at most a third. -/
theorem nineVariable_secondWeight {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (geo : geoForm 3 G) (weights : normalWeights G w) : w (Tuple.sort w 1) ≤ 1/3 := by
  classical
  let σ := Tuple.sort w
  have irr := geo.irreducible
  obtain ⟨a,ha,zero⟩ : ∃ a ∈ G.support, a (σ 0)=0 := by
    by_contra! used
    have dvd : (X (σ 0) : Poly k 9) ∣ G := by
      rw [G.as_sum]
      exact Finset.dvd_sum fun a ha ↦ X_dvd_monomial.mpr (Or.inr (used a ha))
    obtain ⟨Q,eq⟩ := dvd
    have unit := (irr.isUnit_or_isUnit eq).resolve_left (by
      intro h
      simpa using (isUnit_iff_totalDegree_of_isReduced.mp h).2)
    have d := geo.1.totalDegree irr.ne_zero
    rw [eq,totalDegree_mul_of_isDomain (X_ne_zero _) unit.ne_zero,totalDegree_X,
      (isUnit_iff_totalDegree_of_isReduced.mp unit).2] at d
    omega
  have order (j : Fin 9) (ne : j≠σ 0) : w (σ 1) ≤ w j := by
    have nz : σ.symm j≠0 := fun eq ↦ ne ((σ.apply_symm_apply j).symm.trans (congrArg σ eq))
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,σ] using
      Tuple.monotone_sort w (show (1:Fin 9) ≤ σ.symm j from Fin.pos_iff_ne_zero.mpr nz)
  have cost : ∑ j, (a j:ℝ)*w (σ 1) ≤ ∑ j, (a j:ℝ)*w j := by
    apply Finset.sum_le_sum
    intro j _
    by_cases least : j=σ 0
    · simp only [least,zero,Nat.cast_zero,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (order j least) (Nat.cast_nonneg _)
  have degree : a.degree=3 := by rw [Finsupp.degree_eq_weight_one]; exact geo.1 (mem_support_iff.mp ha)
  rw [Finsupp.degree_eq_sum] at degree
  rw [← Finset.sum_mul,← Nat.cast_sum,degree] at cost
  change w (σ 1) ≤ 1/3
  have bound := cost.trans (weights.2 a ha)
  norm_num at bound
  linarith

/-- The four-partial constraint saves a full unit among three weights;
irreducibility saves another sixth at the second lightest weight. -/
theorem nineVariable_lightWeightSum {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (geo : geoForm 3 G) (rank : effective G=9) (weights : normalWeights G w)
    (light : ∀ i,w i ≤ 1/2) : (∑ i,w i) ≤ 23/6 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  have triple : u 0+u 2+u 5 ≤ 1 := nineVariable_binaryPartialWeights geo.1 rank weights
  have second : u 1 ≤ 1/3 := nineVariable_secondWeight geo weights
  have half (i : Fin 9) : u i ≤ 1/2 := light (σ i)
  have total : ∑ i,w i=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7+u 8 := by
    rw [← Equiv.sum_comp σ w]
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    rfl
  linarith [half 3,half 4,half 6,half 7,half 8]

/-- For any fixed frame constant, both the entirely light case and all
linear coordinates of deleted weight at most 75/19 are counted in
twelve original coordinates. These are the actual original box
minima and the actual quotient cubic of the frame. -/
theorem nineVariable_twelveAffordableFrames (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (unit : 1 ≤ A) :
    ∃ M ≥ (1:ℝ), withEpsilon K 12 (fun F B ↦ effective F=9 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ∃ (G : Poly K 9) (w : Vec ℝ 9), quotientFrame F A G w ∧
        ((∀ i,w i ≤ 1/2) ∨ ∃ p, G.degreeOf p=1 ∧ (∑ j ∈ Finset.univ.erase p, w j) ≤ 75/19)) := by
  classical
  obtain ⟨c,hc,minima⟩ := latticeMinima K 12
  let D := c*A*A^(23/6:ℝ)
  have dunit : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc unit)
    (Real.one_le_rpow unit (by norm_num))
  have ap := zero_lt_one.trans_le unit
  have estimate := linearQuotientBox_count boxes latticeMinima resultantCount K 12 0 3 8 (by decide)
    (by decide) (A*A) (A^8*A^(75/19:ℝ)) (by positivity)
  refine ⟨D+1,by linarith,?_⟩
  intro ε hε
  obtain ⟨C,hC,count⟩ := estimate ε hε
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨rank,height,free,G,w,⟨L,onto,values,weights,vertex,box⟩,cases⟩
  have rankG := (surjectiveQuotient_effective L onto values).symm.trans rank
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kernel : finrank K (LinearMap.ker L)=0+3 := by omega
  have big : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le big
  have lower := quotientKernel_firstMinimum_of_shortFree (A:=1) (B:=(D+1)*B) L values
    (by omega) (by simpa only [one_mul] using free) le_rfl (mul_nonneg (by linarith) bp.le)
  rcases cases with light | ⟨p,degree,heavy⟩
  · have sum := nineVariable_lightWeightSum (surjectiveQuotient_geoForm L onto geo values) rankG weights light
    have small := vertexMinimum_of_weightSum (LinearMap.ker L) kernel (by decide) hc unit
      (Height.one_le_mulHeight _) big (by norm_num) height sum (by norm_num) (minima _).2.1 vertex
    change relMinimum (LinearMap.ker L) 1 ≤ D*B at small
    linarith [add_mul D 1 B]
  · apply count F geo B hB
    have long := (le_mul_of_one_le_left bp.le (by linarith : 1 ≤ D+1)).trans lower
    exact ⟨G,L,p,_,onto,values,degree,kernel,long,box B big,weightedLinearQuotientWidths p w unit
      (Height.one_le_mulHeight _) big (by norm_num) (by norm_num) weights.1 height heavy (by norm_num)⟩

end DimensionGrowth
