/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.NormalSectionSingularPoints
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.InitialSectionCounts
public import DimensionGrowth.Sharp.ShortNormals
public import DimensionGrowth.Sharp.QuarticShortLines
import Mathlib.Tactic

/-! Exact endpoint. Adapted from InitialSectionCounts. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane


theorem minimumProduct (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    ∃ A ≥ (1:ℝ), ∀ (p : Point K (m+1)), ∀ B ≥ (1:ℝ), p.mulHeight ≤ B →
      (∏ i : Fin k, pointNormalWidth p (Fin.castLE hk i)) ≤ A*B^((k:ℝ)/m) := by
  obtain ⟨c,hc,compare⟩ := lattice K (m+1)
  let q := (k:ℝ)/m
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨2^k*c^q,one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (Real.one_le_rpow hc hq),?_⟩
  intro p B hB height
  let V := coordinateAnnihilator (K ∙ p.rep)
  have dim : finrank K V = m := by
    have h := coordinateAnnihilator_rank (K ∙ p.rep)
    rw [finrank_span_singleton p.rep_ne_zero] at h
    change 1 + finrank K V = m+1 at h; omega
  let U := ∏ i : Fin k, relMinimum V (i.val+1)
  let T := ∏ i : Fin (finrank K V), relMinimum V (i.val+1)
  have hU : 0 ≤ U := Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (relMinimum_one_le V (by omega) (by omega))
  have bound : T ≤ c*B := by
    have h := (compare V).2.1
    change T ≤ c*planeHeight (coordinateAnnihilator (K ∙ p.rep)) at h
    rw [coordinateAnnihilator_height,planeHeight_pointSpan] at h
    exact h.trans (mul_le_mul_of_nonneg_left height (zero_le_one.trans hc))
  have hp := minimaPrefix_pow_le V (k := k) (t := m-k) (dim.trans (by omega))
  rw [show k+(m-k) = m by omega] at hp
  have pow : U^m ≤ (c*B)^k := hp.trans (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦
    zero_le_one.trans (relMinimum_one_le V (by omega) (by omega))) bound k)
  have cb := mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hB)
  have low : U ≤ (c*B)^q := by
    rw [show q = (k:ℝ)*(m:ℝ)⁻¹ from div_eq_mul_inv ..,Real.rpow_mul cb,Real.rpow_natCast]
    apply (Real.le_rpow_inv_iff_of_pos hU (pow_nonneg cb _) pos).mpr
    rwa [Real.rpow_natCast]
  have widths : (∏ i : Fin k, pointNormalWidth p (Fin.castLE hk i)) = 2^k*U := by
    simp [pointNormalWidth,U,V,Finset.prod_mul_distrib]
  rw [widths]
  exact (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq
    (by rw [Real.mul_rpow (zero_le_one.trans hc) (zero_le_one.trans hB)]; ac_rfl)

open SharpCaps

def sectionPower (r : ℝ) := 1-3/r+3/r^3

theorem prefixEstimate (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ p : Point K (m+4), ∀ B ≥ (1:ℝ), p.mulHeight ≤ B →
      B^(normalPower ↑(m+3:ℕ)) ≤ firstNormal p →
      (∏ i : Fin m, pointNormalWidth p (Fin.castLE (show m+1 ≤ m+3 by omega) i.succ)) ≤
        A*B^(sectionPower ↑(m+3:ℕ)) := by
  obtain ⟨A,hA,boundProd⟩ := minimumProduct latticeMinima K (m+3) (m+1) (by omega) (by omega)
  refine ⟨A,hA,?_⟩
  intro p B hB hp big
  have h := boundProd p B hB hp
  rw [Fin.prod_univ_succ] at h
  let r : ℝ := ↑(m+3:ℕ)
  have bp := zero_lt_one.trans_le hB
  have inc : B^(normalPower r) ≤ pointNormalWidth p (Fin.castLE (by omega : m+1 ≤ m+3) 0) := by
    change _ ≤ 2*firstNormal p
    have nn : 0 ≤ firstNormal p := (Real.rpow_nonneg bp.le _).trans big
    exact big.trans (by linarith)
  have eq : ((m+1:ℕ):ℝ)/r = normalPower r + sectionPower r := by
    dsimp [r,normalPower,sectionPower]; push_cast; field_simp; ring
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos bp (normalPower r))).mp
  refine ((mul_le_mul_of_nonneg_right inc (Finset.prod_nonneg fun i _ ↦ ?_)).trans h).trans_eq ?_
  · unfold pointNormalWidth
    have rank := coordinateAnnihilator_rank (K ∙ p.rep)
    rw [finrank_span_singleton p.rep_ne_zero] at rank
    change 1 + finrank K (coordinateAnnihilator (K ∙ p.rep)) = m+4 at rank
    have size : finrank K (coordinateAnnihilator (K ∙ p.rep)) = m+3 := by omega
    exact mul_nonneg (by norm_num) (zero_le_one.trans (relMinimum_one_le (coordinateAnnihilator (K ∙ p.rep)) (by omega) (by rw [size]; omega)))
  · rw [eq,Real.rpow_add bp]; ring

end DimensionGrowth.SharpPlane
