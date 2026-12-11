/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

/-! Relative archimedean boxes over an arbitrary number field. -/

public noncomputable section
open NumberField
open scoped nonZeroDivisors BigOperators NNReal ENNReal

namespace DimensionGrowth

/-- Scalar integral coordinates in the BOX node, with every complex place
counted according to its multiplicity in the field norm. -/
theorem integralWidth_card (K : Type) [Field K] [NumberField K] (B : ℝ) (hB : 1 ≤ B) :
    CardBound {x : K | integralWidth x B} (3^(Module.finrank ℚ K)*B) := by
  have heq : {x : K | integralWidth x B} =
      {x : K | x-0 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) ∧
        ∀ v : InfinitePlace K, (v x)^(Module.finrank ℚ K) ≤ B} := by
    ext x
    simp only [Set.mem_ofPred_eq, sub_zero, FractionalIdeal.mem_one_iff, integralWidth]
    constructor
    · rintro ⟨hx, hv⟩
      exact ⟨⟨⟨x, hx⟩, RingOfIntegers.map_mk x hx⟩, hv⟩
    · rintro ⟨⟨z, rfl⟩, hv⟩
      exact ⟨z.property, hv⟩
  rw [heq]
  simpa only [Units.val_one, map_one, Rat.cast_one, div_one, max_eq_right hB] using
    fractionalIdealCosetWidth_card (K := K) 1 0 B (zero_le_one.trans hB)

open NumberField.mixedEmbedding MeasureTheory

/-- For an integral tuple with content I, the lattice of admissible rescalings
is I⁻¹. Its Minkowski bound is divided by the absolute norm of I. -/
theorem inverse_content_bound {K : Type} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    let J := Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
    (minkowskiBound K J⁻¹).toReal = (minkowskiBound K 1).toReal / I.absNorm := by
  intro J
  have hN : FractionalIdeal.absNorm (↑J⁻¹ : FractionalIdeal (𝓞 K)⁰ K) = (I.absNorm:ℚ)⁻¹ := by
    simpa only [J, Units.val_inv_eq_inv_val, map_inv₀, Units.val_mk0] using
      congrArg Inv.inv (FractionalIdeal.coeIdeal_absNorm (K := K) I)
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis K J⁻¹,
    volume_fundamentalDomain_fractionalIdealLatticeBasis K 1, hN]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, ENNReal.toReal_mul]
  push_cast
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- One nonzero rescaling gives an integral representative whose archimedean
width is at most a field constant times the relative projective height. -/
theorem balancedRepresentative (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Point K n),
      ∃ a : K, a ≠ 0 ∧ a • x.rep ∈ integralBox K n (C*x.mulHeight) := by
  classical
  let C := (minkowskiBound K 1).toReal + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n x
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ x.rep
  choose y hy using hd
  let dK : K := (d.val:K)
  have hdK : dK ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.prop)
  have hyi (i) : (y i : K) = dK*x.rep i := hy i
  have hvec : (fun i ↦ (y i:K)) = dK • x.rep := funext hyi
  have hy0 : (fun i ↦ (y i:K)) ≠ 0 := hvec ▸ smul_ne_zero hdK x.rep_ne_zero
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy0
  have hz₀ : (y i₀:K) ≠ 0 := hi₀
  have hy' : y ≠ 0 := fun h ↦ hz₀ (by simp [h])
  let I := Ideal.span (Set.range y)
  have hI : I ≠ ⊥ := by
    intro h
    have hz : y i₀ ∈ I := Ideal.subset_span ⟨_, rfl⟩
    rw [h, Submodule.mem_bot] at hz
    exact hz₀ (by rw [hz]; rfl)
  have hN : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI))
  let J := Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
  let M (v : InfinitePlace K) := ⨆ i, v (y i:K)
  have hM (v : InfinitePlace K) : 0 < M v :=
    (InfinitePlace.pos_iff.mpr hz₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have hH : Height.mulHeight (fun i ↦ (y i:K)) = x.mulHeight := by
    rw [hvec, Height.mulHeight_smul_eq_mulHeight _ hdK]
    simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight x.mk_rep
  have hprod : ∏ v, M v ^ v.mult = x.mulHeight*I.absNorm := by
    rw [← hH, NumberField.mulHeight_eq hy0, mul_assoc, mul_comm _ (I.absNorm:ℝ),
      NumberField.absNorm_mul_finprod_finitePlace_eq_one hy', mul_one]
  let r := Module.finrank ℚ K
  let R := (C*x.mulHeight)^((r:ℝ)⁻¹)
  have hR : 0 < R := Real.rpow_pos_of_pos (mul_pos hC x.mulHeight_pos) _
  have hpow : R^r = C*x.mulHeight := Real.rpow_inv_natCast_pow (mul_pos hC x.mulHeight_pos).le
    (Nat.ne_of_gt Module.finrank_pos)
  let f (v : InfinitePlace K) : ℝ≥0 := ⟨R/M v, (div_pos hR (hM v)).le⟩
  have hvolprod : (∏ v, (f v : ℝ)^v.mult) = C/I.absNorm := by
    change (∏ v, (R/M v)^v.mult) = _
    simp only [div_pow, Finset.prod_div_distrib]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    change R^r / (∏ v, M v^v.mult) = _
    rw [hpow, hprod]
    field_simp [x.mulHeight_ne_zero]
  have hvol : minkowskiBound K J⁻¹ < volume (convexBodyLT K f) := by
    rw [convexBodyLT_volume]
    apply (ENNReal.toReal_lt_toReal (minkowskiBound_lt_top ..).ne (by finiteness)).mp
    rw [inverse_content_bound I hI, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      NNReal.coe_prod]
    simp_rw [NNReal.coe_pow, hvolprod]
    calc
      _ < C/I.absNorm := (div_lt_div_iff_of_pos_right hN).mpr (by dsimp [C]; linarith)
      _ ≤ _ := le_mul_of_one_le_left (div_pos hC hN).le (by exact_mod_cast one_le_convexBodyLTFactor K)
  obtain ⟨a, ha, ha0, haPlace⟩ := exists_ne_zero_mem_ideal_lt K J⁻¹ hvol
  refine ⟨a*dK, mul_ne_zero ha0 hdK, ?_, ?_⟩
  · intro i
    have hmem := (FractionalIdeal.mem_inv_iff (I := (I : FractionalIdeal (𝓞 K)⁰ K))
      (FractionalIdeal.coeIdeal_ne_zero.mpr hI)).mp ha (y i)
      (FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp hmem
    change IsIntegral ℤ (a*dK*x.rep i)
    rw [mul_assoc, ← hyi i, ← hz]
    exact z.property
  · intro i v
    change (v (a*dK*x.rep i))^r ≤ _
    rw [mul_assoc, ← hyi i, map_mul, ← hpow]
    apply pow_le_pow_left₀ (mul_nonneg (apply_nonneg ..) (apply_nonneg ..))
    calc
      _ ≤ v a*M v := mul_le_mul_of_nonneg_left (Finite.le_ciSup_of_le i le_rfl) (apply_nonneg ..)
      _ ≤ R := (le_div_iff₀ (hM v)).mp (haPlace v).le

end DimensionGrowth
