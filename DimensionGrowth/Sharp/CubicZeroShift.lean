/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftEstimates

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftBudget
public import DimensionGrowth.Sharp.ShiftDiagonal
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MaskedShiftBudget. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

def Claim.cubicZeroShift : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
    ∀ A M c u : ℝ, 1≤A → 1≤M → 1≤c → 0≤u →
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      ∀ (F : Poly (𝓞 K) n) (D : Submodule K (Vec K n)),
      let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → largeCoefficients g (A*B^(19/25:ℝ)) → shortFree g (A*B) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ (J : Ideal (𝓞 K)) (inJ : J∈primeDyad K Q), J≠I →
      letI : J.IsMaximal := inJ.2.1.isMaximal inJ.1
      letI := Ideal.Quotient.field J
      geoForm 3 (map (Ideal.Quotient.mk J) F) →
      CardBound {h ∈ shiftPool (K:=K) n I B | inReduction D J h} (c*L^n/Q) →
      ∀ f : Vec (𝓞 K) n →₀ ℝ,
        (∀ x, ∃ w : ℝ, 0≤w ∧ w≤1 ∧ f x=w*integralCentered F J x) →
        (∀ x ∈ f.support, x ∈ physicalShiftBox K n (M*B)) →
        (∀ H : Finset (Vec (𝓞 K) n), (H : Set _) ⊆ shiftPool n I B → (∀ h ∈ H, ¬inReduction D J h) →
          (∑ h ∈ H, |finiteShiftPair f f h|)/L^n ≤ u*B^((n:ℝ)-16/5)) →
        |finiteShiftPair f f 0| ≤ C*B^((n:ℝ)-6/5) ∧
        ∀ H : Finset (Vec (𝓞 K) n), (H : Set _) ⊆ shiftPool n I B →
          (∑ h ∈ H, |finiteShiftPair f f h|)/L^n ≤ C*B^((n:ℝ)-16/5)

theorem Result.cubicZeroShift : Claim.cubicZeroShift := by
  intro K _ _ n hn A M c u ao mo co up
  obtain ⟨k,kp,B₁,pointwise⟩ := maskedShiftPair_nonvertex K n (by omega) M 1 mo one_pos
  obtain ⟨B₂,nonvertex⟩ := shiftPool_nonvertex K n A ao
  let a := c*k+u
  have ap : 0 < a := add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans_le co) kp) up
  obtain ⟨d,dp,B₃,diag⟩ := SharpCongruence.diagonalBound K n hn M mo ap.le
  refine ⟨a+d,by positivity,max (max 1 B₁) (max B₂ B₃),?_⟩
  intro B high L Q F D g geo coeff free I inI J inJ ne
  let : J.IsMaximal := inJ.2.1.isMaximal inJ.1
  let _ := Ideal.Quotient.field J
  intro good count f rep supp off
  obtain ⟨⟨bo,h₁⟩,h₂,h₃⟩ := by simpa only [max_le_iff] using high
  have bp := zero_lt_one.trans_le bo
  have lp : 0 < L := Real.rpow_pos_of_pos bp _
  have qp : 0 < Q := Real.rpow_pos_of_pos bp _
  have env (x) : |f x| ≤ 1*|integralCentered F J x| := by
    obtain ⟨w,hp,ho,h⟩ := rep x
    rw [h,abs_mul,abs_of_nonneg hp]
    gcongr
  have allNonzero (H : Finset (Vec (𝓞 K) n)) (sub : (H : Set _) ⊆ shiftPool n I B)
      (nz : 0 ∉ H) : (∑ h ∈ H, |finiteShiftPair f f h|)/L^n ≤ a*B^((n:ℝ)-16/5) := by
    let E := H.filter (inReduction D J)
    have each (h) (hh : h∈E) : |finiteShiftPair f f h| ≤ k*B^((n:ℝ)-2) := by
      have mem := (Finset.mem_filter.mp hh).1
      have ht := nonvertex B h₂ F geo.1 coeff free I inI J inJ ne h (sub mem) (fun e ↦ nz (e ▸ mem))
      exact pointwise B h₁ J inJ F h good ht f f supp env env
    have size : (E.card:ℝ) ≤ c*L^n/Q := by
      have inc : (E:Set _) ⊆ {h ∈ shiftPool (K:=K) n I B | inReduction D J h} :=
        fun _ h ↦ ⟨sub (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
      simpa only [Set.ncard_coe_finset] using (count.subset inc).2
    rw [← Finset.sum_filter_add_sum_filter_not H (inReduction D J),add_div,show a=c*k+u from rfl,add_mul]
    refine add_le_add ?_ (off _ (fun _ h ↦ sub (Finset.mem_filter.mp h).1)
      fun _ h ↦ (Finset.mem_filter.mp h).2)
    calc
      _ ≤ (∑ _h ∈ E, k*B^((n:ℝ)-2))/L^n :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum each) (by positivity)
      _ = (E.card:ℝ)*(k*B^((n:ℝ)-2))/L^n := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (c*L^n/Q)*(k*B^((n:ℝ)-2))/L^n := by gcongr
      _ = c*k*(B^((n:ℝ)-2)/Q) := by field_simp
      _ = _ := by dsimp only [Q]; rw [←Real.rpow_sub bp]; ring_nf
  obtain ⟨raw,zero⟩ := diag B h₃ I inI J inJ F f rep supp allNonzero
  refine ⟨raw.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ap.le) (by positivity)),?_⟩
  intro H sub
  rw [add_mul]
  by_cases z : 0 ∈ H
  · rw [← Finset.sum_erase_add _ _ z,add_div]
    exact add_le_add (allNonzero _ (fun _ h ↦ sub (Finset.mem_of_mem_erase h))
      (Finset.notMem_erase 0 H)) zero
  · exact (allNonzero H sub z).trans (le_add_of_nonneg_right (by positivity))

end DimensionGrowth
