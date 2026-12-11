/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarBoxWeight

/-! Recover the original zeros from the unrestricted Minkowski weight of the polar pencil
estimates in singular codimension four, centered at the same large prime as its displacement rows. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem fourPolar_zeroBoxFirstMoment (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ U > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) →
      J∈primeDyad K (B^(6/5:ℝ)) → ∀ F : Poly (𝓞 K) n, map (Ideal.Quotient.mk I) F≠0 →
      (map (Ideal.Quotient.mk I) F).totalDegree ≤ 3 → ∀ f : Vec (𝓞 K) n →₀ ℝ,
      (∀ x, f x=boxWeight B x*integralCentered F J x) →
      (∀ x ∈ f.support, x ∈ physicalShiftBox K n ((2:ℝ)^finrank ℚ K*B)) →
      let A := {x : Vec (𝓞 K) n | eval x F ∈ I}
      let E := ∑ x ∈ f.support, A.indicator (fun y ↦ f y) x
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (|E|+U*B^((n:ℝ)-2)) := by
  let M := ((Real.exp 1)^Fintype.card (InfinitePlace K))^n
  let W := (2:ℝ)^finrank ℚ K
  have mp : 0 < M := by dsimp only [M]; positivity
  have wo : 1 ≤ W := one_le_pow₀ (by norm_num)
  obtain ⟨U,up,mean⟩ := fifthScale_centering_mean K n W wo
  refine ⟨M*U,mul_pos mp up,?_⟩
  intro B bo I J small large F nz deg f rep supp A E
  have bp := zero_lt_one.trans_le bo
  let μ := (J.absNorm:ℝ)⁻¹
  have non : 0 ≤ μ := inv_nonneg.mpr (Nat.cast_nonneg _)
  obtain ⟨T,mem,mass⟩ := mean B bo I J small large F nz deg
  let Z := {x : Vec (𝓞 K) n | (fun i ↦ (x i:K)) ∈ integralBox K n B ∧ eval x F=0}
  have sub : Z ⊆ (T : Set _) := by
    rintro x ⟨box,zero⟩
    exact (mem x).mpr ⟨zero ▸ I.zero_mem,fun i ↦ ⟨box.1 i,fun v ↦
      (box.2 i v).trans (le_mul_of_one_le_left bp.le (by linarith))⟩⟩
  let finite := T.finite_toSet.subset sub
  have sumEq : ∑ x ∈ T, f x = E := by
    change _ = ∑ x ∈ f.support, A.indicator (fun y ↦ f y) x
    simp only [Set.indicator_apply,←Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro x hx
      obtain ⟨support,hit⟩ := Finset.mem_filter.mp hx
      have box := supp x support
      exact (mem x).mpr ⟨hit,fun i ↦ ⟨box.1 i,fun v ↦ (box.2 i v).trans
        (mul_le_mul_of_nonneg_right (by linarith) bp.le)⟩⟩
    · intro x hx miss
      exact Finsupp.notMem_support_iff.mp fun hit ↦ miss (Finset.mem_filter.mpr ⟨hit,((mem x).mp hx).1⟩)
  have lower (x : Vec (𝓞 K) n) : (if x ∈ Z then 1 else 0 : ℝ) ≤ f x+M*μ := by
    let w := boxWeight B x
    have lo : 0 ≤ w := (shiftBoxWeight_bounds bp x).1
    have cap : w ≤ M := (shiftBoxWeight_bounds bp x).2.1
    have slack := mul_nonneg (sub_nonneg.mpr cap) non
    change _ ≤ f x+M*μ
    rw [rep]
    change _ ≤ w*((if eval x F∈J then 1 else 0)-μ)+M*μ
    by_cases good : x ∈ Z
    · have one : 1 ≤ w := fourPolar_boxWeight_one bp x good.1
      have hit : eval x F∈J := good.2 ▸ J.zero_mem
      rw [ite_eq_left good,ite_eq_left hit]; linarith
    · rw [ite_eq_right good]
      split <;> linarith
  have card : (Z.ncard:ℝ) ≤ |E|+M*U*B^((n:ℝ)-2) := calc
    _ = ∑ x ∈ T, if x ∈ Z then (1:ℝ) else 0 := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      have eq : (T.filter (fun x ↦ x∈Z) : Set _) = Z := by
        ext x; exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun h ↦ Finset.mem_filter.mpr ⟨sub h,h⟩⟩
      exact_mod_cast (congrArg Set.ncard eq.symm).trans (Set.ncard_coe_finset _)
    _ ≤ ∑ x ∈ T, (f x+M*μ) := Finset.sum_le_sum (fun x _ ↦ lower x)
    _ = E+M*((T.card:ℝ)*μ) := by rw [Finset.sum_add_distrib,sumEq]; simp; ring
    _ ≤ |E|+M*(U*B^((n:ℝ)-2)) := add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left mass mp.le)
    _ = _ := by ring
  rw [zeroBox_integral_image]
  exact ⟨finite.image _,(Nat.cast_le.mpr (Set.ncard_image_le finite)).trans card⟩

end DimensionGrowth
