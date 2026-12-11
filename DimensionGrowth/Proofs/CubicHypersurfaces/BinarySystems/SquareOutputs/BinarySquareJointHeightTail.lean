/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalMoments
import Mathlib.Analysis.SpecificLimits.Normed

/-! Summing the actual source and free-plane heights from the cube of
any threshold recovers its inverse, uniformly over the ground field. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

/-- On slopes with joint height at least H³, the first reciprocal moment
is O(1/H). No power loss in the threshold or a logarithm is required. -/
theorem jointHeight_tail (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ {n : ℕ} {F : Poly K n} {U : Submodule K (Vec K n)} (M : SquareFrame F U),
      finrank K U=3 → ∀ (P : Vec K (m+1) →ₗ[K] Vec K 2),Function.Surjective P → ∀ H≥(1:ℝ),
      ∀ T : Finset (Point K 2), (∀ s∈T,H^3≤normalHeight P s*planeHeight (M.fibrePlane s.rep)) →
      ∑ s∈T,H/(normalHeight P s*planeHeight (M.fibrePlane s.rep))≤C := by
  classical
  obtain ⟨a,pa,count⟩ := jointHeight_slopes K m
  refine ⟨8*a,by positivity,?_⟩
  intro n F U M three P sur H ho T lower
  let h (s : Point K 2) := normalHeight P s*planeHeight (M.fibrePlane s.rep)
  have ph := zero_lt_one.trans_le ho
  have ph3 := pow_pos ph 3
  choose lev lo hi using fun s : Point K 2 ↦ exists_nat_pow_near (le_max_left 1 (h s/H^3)) (by norm_num : (1:ℝ)<8)
  let levels := T.image lev
  let bin (j : ℕ) := T.filter (fun s ↦ lev s=j)
  have exactSide (s) (hs : s∈T) : max 1 (h s/H^3)=h s/H^3 := max_eq_right ((one_le_div ph3).mpr (lower s hs))
  have per (j : ℕ) : ∑ s∈bin j,H/(h s)≤(4*a)*(1/2:ℝ)^j := by
    let r := H^3*8^j
    have ru : 1≤r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ho) (one_le_pow₀ (by norm_num))
    have positive := zero_lt_one.trans_le ru
    have range (s) (hs : s∈bin j) : r≤h s ∧ h s≤8*r := by
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hs
      have l := lo s
      have u := hi s
      rw [eq,exactSide s mem] at l u
      have l' := (le_div_iff₀ ph3).mp l
      have u' := (div_lt_iff₀ ph3).mp u
      dsimp [r]
      rw [pow_succ] at u'
      constructor <;> linarith
    have card := count M three P sur (8*r) (by linarith)
    have subset : (bin j : Set (Point K 2))⊆{s | normalHeight P s*planeHeight (M.fibrePlane s.rep)≤2*(8*r)} :=
      fun s hs ↦ (range s hs).2.trans (by linarith)
    have size : ((bin j).card:ℝ)≤a*(8*r)^(2/3:ℝ) :=
      (Nat.cast_le.mpr (by simpa using Set.ncard_le_ncard subset card.1 : (bin j).card≤_)).trans card.2
    have expo : (8*r)^(2/3:ℝ)=(2*H*(2:ℝ)^j)^2 := by
      have cube : 8*r=(2*H*(2:ℝ)^j)^3 := by
        dsimp only [r]
        rw [mul_pow,←pow_mul, mul_comm j 3,pow_mul]
        ring
      rw [cube,← Real.rpow_natCast_mul (by positivity : (0:ℝ)≤2*H*2^j)]
      norm_num
    calc _ ≤ ∑ _s∈bin j,H/r := Finset.sum_le_sum (fun s h ↦ div_le_div_of_nonneg_left ph.le positive (range s h).1)
         _ = ((bin j).card:ℝ)*(H/r) := by simp
         _ ≤ (a*(8*r)^(2/3:ℝ))*(H/r) := mul_le_mul_of_nonneg_right size (by positivity)
         _ = _ := by
           dsimp only [r]
           rw [expo,show (8:ℝ)^j=((2:ℝ)^j)^3 by rw [←pow_mul,mul_comm j 3,pow_mul];norm_num,
             div_pow,one_pow]
           field_simp [ph.ne'];ring
  calc _ = ∑ j∈levels,∑ s∈bin j,H/(h s) := (Finset.sum_fiberwise_of_maps_to (fun s hs ↦ Finset.mem_image_of_mem lev hs) _).symm
       _ ≤ ∑ j∈levels,(4*a)*(1/2:ℝ)^j := Finset.sum_le_sum fun j _ ↦ per j
       _ ≤ _ := by
         rw [← Finset.mul_sum]
         have sum := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).sum_le_tsum levels (fun j _ ↦ pow_nonneg (by norm_num) j)
         rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)] at sum
         norm_num at sum
         nlinarith only [mul_le_mul_of_nonneg_left sum pa.le]

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
