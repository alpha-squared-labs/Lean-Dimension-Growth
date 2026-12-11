/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkGaussQuotient
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkRationalityCriterion
import Mathlib.Tactic

/-! A finite difference of the original entire Fredholm determinant
has meromorphic continuation to all p-adic discs. The numerator and
denominator used for continuation both have constant coefficient one. -/
@[expose] public noncomputable section
open PowerSeries Filter
open scoped Classical Topology
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [NormedField K] [IsUltrametricDist K]

def DworkEntireUnit (F : PowerSeries K) : Prop :=
  constantCoeff F=1 ∧ ∀ x : K,∃ v,DworkGaussValue (rescale x F) v

def DworkMeromorphicUnit (F : PowerSeries K) : Prop :=
  ∃ H G : PowerSeries K,DworkEntireUnit H ∧ DworkEntireUnit G ∧ H*F=G

theorem DworkEntireUnit.mul {F G : PowerSeries K} (f : DworkEntireUnit F) (g : DworkEntireUnit G) :
    DworkEntireUnit (F*G) := by
  refine ⟨by rw [map_mul,f.1,g.1,one_mul],?_⟩
  intro x
  obtain ⟨v,h⟩ := f.2 x
  obtain ⟨w,t⟩ := g.2 x
  rw [map_mul]
  exact ⟨v*w,h.mul t⟩

omit [IsUltrametricDist K] in
theorem DworkEntireUnit.rescale {F : PowerSeries K} (f : DworkEntireUnit F) (q : K) :
    DworkEntireUnit (PowerSeries.rescale q F) := by
  refine ⟨by rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff,f.1],?_⟩
  intro x
  rw [rescale_rescale]
  exact f.2 _

omit [IsUltrametricDist K] in
theorem DworkEntireUnit.meromorphic {F : PowerSeries K} (f : DworkEntireUnit F) : DworkMeromorphicUnit F := by
  refine ⟨1,F,⟨map_one _,fun x ↦ ?_⟩,f,one_mul _⟩
  rw [map_one]
  exact ⟨1,⟨zero_lt_one,fun i ↦ by by_cases h : i=0 <;> simp [coeff_one,h],0,by simp⟩⟩

theorem DworkMeromorphicUnit.delta {F : PowerSeries K} (f : DworkMeromorphicUnit F) (q : K) :
    DworkMeromorphicUnit (dworkDelta q F) := by
  obtain ⟨H,G,h,g,e⟩ := f
  have c := congrArg constantCoeff e
  simp only [map_mul,h.1,g.1,one_mul] at c
  have s : constantCoeff (rescale q F)=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff,c]
  refine ⟨H*rescale q G,G*rescale q H,h.mul (g.rescale q),g.mul (h.rescale q),?_⟩
  rw [←e,map_mul,dworkDelta]
  have inv := PowerSeries.mul_inv_cancel (rescale q F) (s ▸ one_ne_zero)
  linear_combination (H*rescale q H*F)*inv

theorem DworkMeromorphicUnit.iterate {F : PowerSeries K} (f : DworkMeromorphicUnit F) (q : K) (n : ℕ) :
    DworkMeromorphicUnit ((dworkDelta q)^[n] F) := by
  induction n with
  | zero => exact f
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.delta q

theorem dworkMeromorphicUnit_discs {p : ℕ} [Fact p.Prime] {F : PowerSeries (PadicComplex p)}
    (f : DworkMeromorphicUnit F) : DworkMeromorphicDiscs F := by
  intro A _
  obtain ⟨H,G,h,g,e⟩ := f
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt A (by exact_mod_cast (Fact.out : p.Prime).one_lt : 1<(p:ℝ))
  let x := (p:PadicComplex p)⁻¹^n
  have size : ‖x‖=(p:ℝ)^n := by
    have pp : ‖(p:PadicComplex p)‖=(p:ℝ)⁻¹ := by
      simpa using (PadicComplex.norm_extends' p (p:ℚ_[p])).trans (Padic.norm_p (p:=p))
    simp [x,norm_pow,norm_inv,pp]
  obtain ⟨v,hv⟩ := h.2 x
  obtain ⟨w,hw⟩ := g.2 x
  refine ⟨_,max v w,H,G,hn.le,hv.1.le.trans (le_max_left ..),h.1,e,?_,?_⟩
  · intro i; simpa [coeff_rescale,norm_mul,norm_pow,size,mul_comm] using (hv.2.1 i).trans (le_max_left v w)
  · intro i; simpa [coeff_rescale,norm_mul,norm_pow,size,mul_comm] using (hw.2.1 i).trans (le_max_right v w)

theorem dworkFredholm_entireUnit {J : Type} [Fintype J] [CompleteSpace K] {q : ℕ} (large : 1<q)
    {G : MvPowerSeries J K} {ρ : ℝ} (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) :
    DworkEntireUnit (PowerSeries.mk (dworkFredholmCoeff q G)) := by
  have c : constantCoeff (PowerSeries.mk (dworkFredholmCoeff q G))=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_mk,dworkFredholm_constant large pos small bound]
  refine ⟨c,?_⟩
  intro x
  apply dworkGaussValue_exists
  · rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff,c]
  · simpa only [coeff_rescale,coeff_mk,mul_comm (x^_) _] using (dworkFredholm_entire large pos small bound x).tendsto_atTop_zero

end DimensionGrowth.BettiPhaseGraph
