/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticDivisors
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import Mathlib.Tactic

/-! Charge low-height divisors just once, even if they occur in many sections. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

def Claim.quarticSmallDivisors : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ),
    ∃ A > (0:ℝ), ∀ F : Poly K (d+3), geoForm 4 F → ∀ B ≥ (1:ℝ),
      CardBound (atHeight {q | ∃ U ∈ linearDivisors F, planeHeight U ≤ B^2 ∧ q ∈ linearPoints U} B)
        (A*B^(d+1))

theorem Result.quarticSmallDivisors : Claim.quarticSmallDivisors := by
  intro K _ _ d
  obtain ⟨C,hC,planes⟩ := linearSpacePoint_height_count K (d+3) d
  obtain ⟨H,hH,heights⟩ := Result.quarticDivisors K d
  have cp := zero_lt_one.trans_le hC
  refine ⟨6*C*H,by positivity,?_⟩
  intro F geo B hB
  have bp := zero_lt_one.trans_le hB
  obtain ⟨count,_,sum⟩ := heights _ LinearMap.id Function.injective_id F geo
  simp only [Submodule.map_id] at count sum
  let S := {U ∈ linearDivisors F | planeHeight U ≤ B^2}
  obtain ⟨finite,size⟩ := count (B^2) (one_le_pow₀ hB)
  rw [Real.sqrt_sq bp.le] at size
  let T := finite.toFinset
  let f (U : S) := atHeight (linearPoints U.val) B
  have each (U : S) := planes U.val U.property.1.1 B hB
  let _ := finite.fintype
  have total : ∑ i : S, (planeHeight i.val)⁻¹ ≤ 5*H := by
    have h := sum T (fun _ h ↦ (finite.mem_toFinset.mp h).1)
    refine le_trans (le_of_eq ?_) h
    exact Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ finite.mem_toFinset.mpr i.property)
      (fun _ _ _ _ he ↦ Subtype.ext he) (fun x hx ↦ ⟨⟨x,finite.mem_toFinset.mp hx⟩,Finset.mem_univ _,rfl⟩)
      (fun _ _ ↦ rfl)
  have bound : CardBound (⋃ i : S, f i) (6*C*H*B^(d+1)) := by
    refine ⟨Set.finite_iUnion fun i ↦ (each i).1,?_⟩
    calc
      _ ≤ ∑ i, ((f i).ncard:ℝ) := by exact_mod_cast Set.ncard_iUnion_le_of_fintype f
      _ ≤ ∑ i : S, C*(B^d+B^(d+1)/planeHeight i.val) := Finset.sum_le_sum fun i _ ↦ (each i).2
      _ = C*((S.ncard:ℝ)*B^d+B^(d+1)*∑ i : S, (planeHeight i.val)⁻¹) := by
        simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
          nsmul_eq_mul,div_eq_mul_inv,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      _ ≤ C*(H*B*B^d+B^(d+1)*(5*H)) := by gcongr
      _ = _ := by ring
  exact bound.subset (fun _ h ↦ Set.mem_iUnion.mpr (by
    obtain ⟨⟨V,hV,low,mem⟩,height⟩ := h
    exact ⟨⟨V,hV,low⟩,mem,height⟩))

end DimensionGrowth
