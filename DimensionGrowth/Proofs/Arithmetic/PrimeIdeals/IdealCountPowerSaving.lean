/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeBoundaryCount
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.NormLeOneLipschitz

/-! A power-saving remainder for the number of nonzero integral ideals. We
count each ordinary ideal class in the unit fundamental cone and multiply its
lattice discrepancy by the exact torsion factor. -/

public noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units Module MeasureTheory Set
open scoped nonZeroDivisors Pointwise

namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

/-- All nonzero integral ideals with absolute norm at most the real cutoff. -/
@[expose] def integralIdealsUpTo (x : ℝ) : Finset (Ideal (𝓞 K))⁰ :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) ⌈x⌉₊).subset
    (show {I : (Ideal (𝓞 K))⁰ | ((I : Ideal (𝓞 K)).absNorm : ℝ) ≤ x} ⊆ _ from
      fun _ h ↦ by exact_mod_cast h.trans (Nat.le_ceil x))).toFinset

@[simp] theorem mem_integralIdealsUpTo (x : ℝ) (I : (Ideal (𝓞 K))⁰) :
    I ∈ integralIdealsUpTo K x ↔ ((I : Ideal (𝓞 K)).absNorm : ℝ) ≤ x :=
  Set.Finite.mem_toFinset _

private def classCount (C : ClassGroup (𝓞 K)) (x : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // ((I : Ideal (𝓞 K)).absNorm : ℝ) ≤ x ∧ ClassGroup.mk0 I = C}

/-- Multiplication by a representative of the inverse class counts exactly
the principal multiples in the dilated norm range. -/
private theorem classCount_eq_principal (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (x : ℝ) :
    classCount K C x = Nat.card {I : (Ideal (𝓞 K))⁰ //
      (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal (I : Ideal (𝓞 K)) ∧
      ((I : Ideal (𝓞 K)).absNorm : ℝ) ≤ x * (J : Ideal (𝓞 K)).absNorm} := by
  unfold classCount
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr (((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _))
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, map_mul, hJ,
    inv_mul_eq_one, Nat.cast_mul, mul_comm x, eq_comm, and_comm, and_congr_left_iff]
  exact fun _ ↦ (mul_le_mul_iff_of_pos_left
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J))).symm

private theorem dilate_normLeOne (c : ℝ) (hc : 0 < c) :
    c • normLeOne K = {z | z ∈ fundamentalCone K ∧
      mixedEmbedding.norm z ≤ c ^ finrank ℚ K} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨cone, size⟩ := mem_normLeOne.mp hy
    refine ⟨(smul_mem_iff_mem hc.ne').mpr cone, ?_⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos hc]
    exact mul_le_of_le_one_right (pow_nonneg hc.le _) size
  · rintro ⟨cone, size⟩
    refine ⟨c⁻¹ • z, mem_normLeOne.mpr ⟨(smul_mem_iff_mem (inv_ne_zero hc.ne')).mpr cone, ?_⟩,
      smul_inv_smul₀ hc.ne' z⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr hc), inv_pow,
      inv_mul_le_iff₀ (pow_pos hc _), mul_one]
    exact size

private theorem classCount_lattice (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (x c : ℝ) (hc : 0 < c)
    (scale : c ^ finrank ℚ K = x * (J : Ideal (𝓞 K)).absNorm) :
    ((c • normLeOne K) ∩ (idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard =
      classCount K C x * torsionOrder K := by
  rw [classCount_eq_principal K C J hJ, card_isPrincipal_dvd_norm_le, dilate_normLeOne K c hc, scale]
  change Nat.card _ = Nat.card _
  refine Nat.card_congr ⟨fun z ↦ ⟨⟨z.val, z.property.1.1, z.property.2⟩, z.property.1.2⟩,
    fun z ↦ ⟨z.val.val, ⟨z.val.property.1, z.property⟩, z.val.property.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem classCount_powerSaving (C : ClassGroup (𝓞 K)) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ x →
      |(classCount K C x : ℝ) - ρ*x| ≤ A*x^(1-(finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  let L := idealLattice K (FractionalIdeal.mk0 K J)
  obtain ⟨D, hD, bound⟩ := latticeBoundaryCount (E := mixedSpace K) (D := normLeOne K)
    L volume (isBounded_normLeOne K)
    (isLipschitzParametrizable_frontier_normLeOne K)
  let n := finrank ℚ K
  let j : ℝ := (J : Ideal (𝓞 K)).absNorm
  let θ := 1 - (n : ℝ)⁻¹
  let t : ℝ := torsionOrder K
  let V := volume.real (normLeOne K) / ZLattice.covolume L volume
  have j1 : 1 ≤ j := by
    dsimp [j]
    exact_mod_cast (show 1 ≤ (J : Ideal (𝓞 K)).absNorm from Ideal.absNorm_pos_of_nonZeroDivisors J)
  have hj : 0 < j := zero_lt_one.trans_le j1
  have ht : 0 < t := Nat.cast_pos.mpr (torsionOrder_pos K)
  have hn : 0 < n := finrank_pos
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hV : 0 < V := by
    apply div_pos _ (ZLattice.covolume_pos L volume)
    rw [measureReal_def, volume_normLeOne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (regulator_pos K).le]
    rw [ENNReal.coe_toReal, NNReal.coe_real_pi]
    exact mul_pos (mul_pos (by positivity) (pow_pos Real.pi_pos _)) (regulator_pos K)
  refine ⟨V*j/t, D*j^θ/t, by positivity, by positivity, ?_⟩
  intro x hx
  have xpos := zero_lt_one.trans_le hx
  have prodPos := mul_pos xpos hj
  let c := (x*j) ^ (n : ℝ)⁻¹
  have hc : 1 ≤ c := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hx j1) (by positivity)
  have top : c ^ n = x*j := Real.rpow_inv_natCast_pow prodPos.le hn.ne'
  have edge : c ^ (n-1) = x^θ*j^θ := by
    rw [← Real.mul_rpow xpos.le hj.le]
    change ((x*j)^(n:ℝ)⁻¹)^(n-1) = _
    rw [← Real.rpow_mul_natCast prodPos.le, Nat.cast_sub hn, Nat.cast_one]
    congr 1
    dsimp only [θ]
    field_simp
  have count := bound c hc
  rw [mixedEmbedding.finrank] at count
  have size := classCount_lattice K C J hJ x c (zero_lt_one.trans_le hc) top
  change |(((c • normLeOne K) ∩ (L : Set (mixedSpace K))).ncard : ℝ) - V*c^n| ≤ D*c^(n-1) at count
  rw [size, Nat.cast_mul, top, edge] at count
  have scaled : ((classCount K C x : ℝ) - V*j/t*x)*t =
      (classCount K C x : ℝ)*t - V*(x*j) := by field_simp
  apply le_of_mul_le_mul_right _ ht
  calc
    |(classCount K C x : ℝ) - V*j/t*x| * t = |(classCount K C x : ℝ)*t - V*(x*j)| := by
      rw [← scaled, abs_mul, abs_of_pos ht]
    _ ≤ D*(x^θ*j^θ) := count
    _ = D*j^θ/t*x^θ*t := by field_simp

/-- The ordinary ideal count in every fixed number field has a positive
linear main term and the boundary-order error, at every real cutoff ≥ 1. -/
theorem integralIdealsUpTo_powerSaving :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ x →
      |((integralIdealsUpTo K x).card : ℝ) - ρ*x| ≤ A*x^(1-(finrank ℚ K : ℝ)⁻¹) := by
  classical
  choose ρ A pos nonneg estimate using classCount_powerSaving K
  refine ⟨∑ C, ρ C, ∑ C, A C, Finset.sum_pos (fun C _ ↦ pos C) Finset.univ_nonempty,
    Finset.sum_nonneg (fun C _ ↦ nonneg C), ?_⟩
  intro x hx
  have part (C : ClassGroup (𝓞 K)) : ((integralIdealsUpTo K x).filter
      (fun I ↦ ClassGroup.mk0 I = C)).card = classCount K C x := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ by simp [mem_integralIdealsUpTo])
  have count : (integralIdealsUpTo K x).card = ∑ C, classCount K C x := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ClassGroup.mk0) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    simp_rw [part]
  rw [count, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun C _ ↦ estimate C x hx))

end DimensionGrowth
