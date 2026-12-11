/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.LinearQuotientCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The rank-five linear branch of the count for cones over cubic threefolds over an arbitrary fixed
number field. The exceptional intersection is counted in the original
box, and the two long vertex directions are retained in every other fibre. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem quinaryWidths {B H A U : ℝ} (bo : 1 ≤ B) (ho : 1 ≤ H)
    (uo : 1 ≤ U) (small : H ≤ A*B) (p : Fin 5) (w : Vec ℝ 5) (weights : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (product : (∏ j ∈ Finset.univ.erase p, H^(w j)) ≤ H^2) :
    let T (i : Fin 5) := U*B*H^(w i)
    (∀ i, B ≤ T i ∧ T i ≤ (U*A)*B^2) ∧
      (∏ i ∈ Finset.univ.erase p, T i) ≤ (U^4*A^2)*B^6 := by
  intro T
  have bp := zero_lt_one.trans_le bo
  have up := zero_lt_one.trans_le uo
  have hp := zero_lt_one.trans_le ho
  constructor
  · intro i
    have one := Real.one_le_rpow ho (weights i).1
    have bound : H^(w i) ≤ A*B :=
      ((Real.rpow_le_rpow_of_exponent_le ho (weights i).2).trans_eq (Real.rpow_one H)).trans small
    refine ⟨(le_mul_of_one_le_left bp.le uo).trans (le_mul_of_one_le_right (mul_nonneg up.le bp.le) one),?_⟩
    exact (mul_le_mul_of_nonneg_left bound (mul_nonneg up.le bp.le)).trans_eq (by ring)
  · change (∏ j ∈ Finset.univ.erase p, U*B*H^(w j)) ≤ _
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ p)]
    change (U*B)^4 * (∏ j ∈ Finset.univ.erase p, H^(w j)) ≤ _
    exact (mul_le_mul_of_nonneg_left (product.trans (pow_le_pow_left₀ hp.le small 2))
      (pow_nonneg (mul_nonneg up.le bp.le) _)).trans_eq (by ring)

/-- On the long-vertex branch the four quotient widths contribute at most
O(B^6). Divisibility removes one power, and the fibre contributes B^a
for a kernel of rank a+2, giving the projective exponent a+5. -/
theorem threefoldBase_longLinearCount (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount)
    (K : Type) [Field K] [NumberField K] (a : ℕ) (A : ℝ) (hA : 1 < A) :
    withEpsilon K ((a+1)+6) (longLinearThreefoldQuotient a A) := by
  have posA := zero_lt_one.trans hA
  intro η hη
  obtain ⟨C,hC,count⟩ := linearQuotientBox_count boxes lattice lin K ((a+1)+6) a 2 4 (by decide) (by omega)
    (A*A) (A^4*A^2) (by positivity) η hη
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨low,G,w,L,p,onto,values,geoG,rankG,weights,long,linear,product,box⟩
  apply count F geo B hB
  have bo : 1 ≤ B := by linarith
  have ho : 1 ≤ A*coeffHeight F := one_le_mul_of_one_le_of_one_le hA.le (Height.one_le_mulHeight _)
  let T (i : Fin 5) := A*B*(A*coeffHeight F)^(w i)
  have bounds := quinaryWidths bo ho hA.le (mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ A))
    p w weights.1 product
  refine ⟨G,L,p,T,onto,values,le_antisymm linear (effective_degreeOf_pos rankG p),?_,long.le,box,bounds⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  omega

end DimensionGrowth
