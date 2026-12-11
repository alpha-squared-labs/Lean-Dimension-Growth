/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityLifts
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes

/-! Arithmetic exceptional shifts in the quadric-span count in effective rank at least ten. For a
vector outside a subspace, a short equation of the original subspace gives one nonzero integral
value divisible by every prime giving a false membership. -/

public noncomputable section
open Module NumberField Matrix
open scoped Classical
namespace DimensionGrowth

theorem shiftFalse_certificate (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    ∃ H ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ (D : Submodule K (Vec K n)), planeHeight D ≤ A*B^A →
      ∀ (h : Vec (𝓞 K) n), (fun i ↦ (h i : K)) ∈ integralBox K n B → (fun i ↦ (h i : K)) ∉ D →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ B^H ∧
        ∀ J : Ideal (𝓞 K), inReduction D J h → z ∈ J := by
  classical
  obtain ⟨u,_,heightBound⟩ := constant_times_power_bound A A
  obtain ⟨t,_,frame⟩ := flagSmallPlaneBasis K n u
  obtain ⟨H,one,cap⟩ := constant_times_power_bound ((n:ℝ)^finrank ℚ K) (t+1)
  refine ⟨H,one,?_⟩
  intro B two D height h point outside
  have bp : 0 < B := by linarith
  let N := coordinateAnnihilator D
  obtain ⟨e,small⟩ := frame B two N (by
    rw [show N = coordinateAnnihilator D from rfl,coordinateAnnihilator_height]
    exact height.trans (heightBound B two))
  let M := Matrix.of fun i ↦ (e i : Vec K n)
  have ker : LinearMap.ker M.mulVecLin = D := by
    rw [← coordinateAnnihilator_frame M,show Submodule.span K (Set.range M.row) = N from subspaceBasis_span e]
    exact coordinateAnnihilator_involutive D
  have vne : M.mulVec (fun j ↦ (h j : K)) ≠ 0 := fun z ↦ outside (ker ▸ z)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp vne
  let a : Vec (𝓞 K) n := fun j ↦ ⟨(e i : Vec K n) j,(small i).1 j⟩
  have dotcast (v : Vec (𝓞 K) n) : ((a ⬝ᵥ v : 𝓞 K):K) = (e i : Vec K n) ⬝ᵥ (fun j ↦ (v j : K)) := by
    simp only [dotProduct,RingOfIntegers.coe_eq_algebraMap,map_sum,map_mul]
    rfl
  let z := a ⬝ᵥ h
  have nz : z ≠ 0 := by
    intro hz
    apply hi
    change (e i : Vec K n) ⬝ᵥ (fun j ↦ (h j : K)) = 0
    rw [← dotcast,show a ⬝ᵥ h = 0 from hz]
    rfl
  have sz := integralDot_width (Real.rpow_nonneg bp.le t) bp.le (small i) point
  refine ⟨z,nz,(norm_le_relativeWidth (by positivity) z ((dotcast h).symm ▸ sz)).trans ?_,?_⟩
  · simpa only [Real.rpow_add bp,Real.rpow_one,mul_assoc] using cap B two
  · rintro J ⟨v,inside,congruent⟩
    have zv : a ⬝ᵥ v = 0 := RingOfIntegers.coe_injective ((dotcast v).trans
      ((mem_coordinateAnnihilator D _).mp (e i).property _ inside))
    have difference : z = a ⬝ᵥ (h-v) := by rw [dotProduct_sub,zv,sub_zero]
    rw [difference]
    exact J.sum_mem (fun j _ ↦ J.mul_mem_left _ (congruent j))

/-- At the scale Q = B^β, an individual nonzero certificate of norm at
most B^H can vanish at no more than H/β primes of the entire dyad. -/
theorem shiftCertificate_primeCount {K : Type} [Field K] [NumberField K] {B β H : ℝ}
    (big : 1 < B) (pos : 0 < β) (z : 𝓞 K) (nz : z ≠ 0) (size : ((Ideal.span {z}).absNorm:ℝ) ≤ B^H) :
    CardBound {J ∈ primeDyad K (B^β) | z ∈ J} (H/β) := by
  classical
  let S := {J ∈ primeDyad K (B^β) | z ∈ J}
  have finite : S.Finite := (primeDyad_finite K _).subset (fun _ h ↦ h.1)
  let T := finite.toFinset
  have mem (J) (h : J ∈ T) := finite.mem_toFinset.mp h
  have count := (certificate_product_bound K (Real.rpow_nonneg (zero_le_one.trans big.le) β) T
    (fun J h ↦ (mem J h).1) z nz (fun J h ↦ (mem J h).2)).trans size
  rw [← Real.rpow_mul_natCast (zero_le_one.trans big.le),Real.rpow_le_rpow_left_iff big] at count
  refine ⟨finite,?_⟩
  rw [Set.ncard_eq_toFinset_card S finite]
  exact (le_div_iff₀ pos).mpr (by simpa only [mul_comm β] using count)

end DimensionGrowth
