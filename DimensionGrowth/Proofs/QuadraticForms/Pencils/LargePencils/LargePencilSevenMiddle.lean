/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargeRegularPencilHeights
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilPrimeBox
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilScaledModel
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShortFreeCount
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagShiftPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction

/-! Projective height transfer for a regular pencil in seven tangent
variables over each fixed number field. -/
public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical Topology
namespace DimensionGrowth.RegularPencil

/-- A bound on the nonopposite rows in the nine effective variables
gives the sharp low-coefficient, short-vertex-free estimate in the
original projective coordinates. -/
theorem seven_shortFree_of_nonopposite (localRows : effectiveNonoppositeRows 7)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10 ≤ n) :
    ∃ M ≥ (1 : ℝ), sharp K n (fun F B ↦ pencilCase F 7 Pencil.regular ∧
      coeffHeight F ≤ B^(19/25 : ℝ) ∧ shortFree F (M*B)) := by
  apply shortFreeSharp_of_integralBoxes K n ten _ (fun geo nz branch ↦ pencilCase_scale geo.1 nz branch)
  intro A oneA
  obtain ⟨p,c,cp,B₁,box⟩ := primeBox_of_nonopposite K 7 n (by decide) (by omega) localRows
  obtain ⟨B₂,nonvertex⟩ := shiftPool_nonvertex K n A oneA
  obtain ⟨D,certificate⟩ := pencilCase_certificate 7 n K
  let H := max 1 (2*(D:ℝ))
  obtain ⟨B₃,choose⟩ := exists_good_prime K numberFieldPrimeEstimates H (4/5) (le_max_left ..) (by norm_num)
  obtain ⟨B₄,threshold⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((p:ℝ)^finrank ℚ K))
  refine ⟨c,cp,A,oneA,max (max 2 B₁) (max B₂ (max B₃ B₄)),?_⟩
  intro B high F hom width g geo branch coeff free
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨two,t₁⟩ := max_le_iff.mp early
  obtain ⟨t₂,later⟩ := max_le_iff.mp late
  obtain ⟨t₃,t₄⟩ := max_le_iff.mp later
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  obtain ⟨sep,large⟩ := threshold B t₄
  obtain ⟨z,nz,sz,keep⟩ := certificate F (B^(2:ℝ)) (by rw [Real.rpow_two]; nlinarith) hom width geo branch
  let S : Finset (𝓞 K) := {z}
  have card : (S.card : ℝ) ≤ H := by simpa only [S,Finset.card_singleton,Nat.cast_one] using le_max_left 1 (2*(D:ℝ))
  have size (u) (h : u ∈ S) : u ≠ 0 ∧ |(Algebra.norm ℚ (u:K):ℚ)| ≤ B^H := by
    obtain rfl : u=z := Finset.mem_singleton.mp h
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at sz
    exact ⟨nz,sz.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))⟩
  obtain ⟨I,small,_,avoidI⟩ := choose B t₃ S (B^(4/5:ℝ)) card le_rfl size
  obtain ⟨J,big,_,avoidJ⟩ := choose B t₃ S (B^(6/5:ℝ)) card (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) size
  have apart : I ≠ J := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc 2*B^(4/5:ℝ) < B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
         _ = B^(6/5:ℝ) := by rw [←Real.rpow_add bp]; norm_num
  let : I.IsMaximal := small.2.1.isMaximal small.1
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field I
  let _ := Ideal.Quotient.field J
  have ki := keep (𝓞 K ⧸ I) (Ideal.Quotient.mk I)
    (fun h ↦ avoidI z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have kj := keep (𝓞 K ⧸ J) (Ideal.Quotient.mk J)
    (fun h ↦ avoidJ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  apply box B t₁ I J small big apart F hom ki.1.irreducible.ne_zero
    (shiftPrime_largeCharacteristic K large big (Ideal.Quotient.mk J) Ideal.mk_ker) kj.1 kj.2
  refine Or.inr ⟨ten,?_⟩
  intro h pool closed
  by_contra ne
  have survives := nonvertex B t₂ F (hom.map _) coeff free I small J big apart.symm h pool ne
  rw [shiftIntegralPolar_map] at survives
  exact survives (by simpa only [vertex,Set.mem_ofPred_eq,polar,shiftIntegralPolar,smul_eq_C_mul] using closed)

/-- The original ambient dimensions ten and eleven in the strict
middle coefficient-height range of the count for large regular binary pencils. -/
theorem ordinaryRegularNineMiddle_of_nonopposite (localRows : effectiveNonoppositeRows 7) :
    ordinaryRegularNineMiddle := by
  intro K _ _ n ten _
  obtain ⟨M,one,count⟩ := seven_shortFree_of_nonopposite localRows K n ten
  exact ⟨M,one,count.withEpsilon.monoFamily (fun _ _ _ h ↦ ⟨h.1,h.2.2.1.le,h.2.2.2⟩)⟩

end DimensionGrowth.RegularPencil
