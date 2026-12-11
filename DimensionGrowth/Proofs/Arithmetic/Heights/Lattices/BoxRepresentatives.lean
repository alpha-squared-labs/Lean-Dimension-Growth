/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

/-! Normalizing the content of an integral projective representative
while retaining the individual coordinate widths of its box. -/

public noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Module
open scoped nonZeroDivisors BigOperators NNReal ENNReal
namespace DimensionGrowth

/-- Over a fixed number field, every integral vector can be rescaled to
bounded content. Each archimedean absolute value of the multiplier has
bounded relative width, independently of the vector and its dimension. -/
theorem integralRepresentative_boundedContent (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} (x : Vec (𝓞 K) n), x ≠ 0 →
      ∃ (a : K) (z : Vec (𝓞 K) n), a ≠ 0 ∧ (∀ i, (z i : K) = a * (x i : K)) ∧
        (∀ v : InfinitePlace K, (v a)^finrank ℚ K ≤ C) ∧
        ((Ideal.span (Set.range z)).absNorm : ℝ) ≤ C := by
  classical
  let C := (minkowskiBound K 1).toReal + 1
  have one : 1 ≤ C := le_add_of_nonneg_left ENNReal.toReal_nonneg
  refine ⟨C, one, ?_⟩
  intro n x nx
  let I := Ideal.span (Set.range x)
  have nI : I ≠ ⊥ := by
    intro eq
    apply nx
    funext i
    have h : x i ∈ I := Ideal.subset_span (Set.mem_range_self i)
    simpa [eq] using h
  have posN : 0 < (I.absNorm : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nI))
  let d := finrank ℚ K
  let R := (C / I.absNorm)^((d:ℝ)⁻¹)
  have posR : 0 < R := Real.rpow_pos_of_pos (div_pos (zero_lt_one.trans_le one) posN) _
  have radius : R^d = C / I.absNorm := Real.rpow_inv_natCast_pow
    (div_nonneg (zero_le_one.trans one) posN.le) finrank_pos.ne'
  let f (_ : InfinitePlace K) : ℝ≥0 := ⟨R,posR.le⟩
  have prodF : (∏ v : InfinitePlace K, (f v : ℝ)^v.mult) = C / I.absNorm := by
    change (∏ v : InfinitePlace K, R^v.mult) = _
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, radius]
  let J := Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr nI)
  have vol : minkowskiBound K J⁻¹ < volume (convexBodyLT K f) := by
    rw [convexBodyLT_volume]
    apply (ENNReal.toReal_lt_toReal (minkowskiBound_lt_top ..).ne (by finiteness)).mp
    rw [inverse_content_bound I nI, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.coe_toReal, NNReal.coe_prod]
    simp_rw [NNReal.coe_pow, prodF]
    calc
      _ < C / I.absNorm := (div_lt_div_iff_of_pos_right posN).mpr (by dsimp [C]; linarith)
      _ ≤ _ := le_mul_of_one_le_left (div_nonneg (zero_le_one.trans one) posN.le)
        (by exact_mod_cast one_le_convexBodyLTFactor K)
  obtain ⟨a, ha, na, size⟩ := exists_ne_zero_mem_ideal_lt K J⁻¹ vol
  have integral (i) : ∃ t : 𝓞 K, (t : K) = a * (x i : K) := by
    exact (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff
      (I := (I : FractionalIdeal (𝓞 K)⁰ K)) (FractionalIdeal.coeIdeal_ne_zero.mpr nI)).mp ha
        (x i) (FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.subset_span ⟨i,rfl⟩)))
  choose z coord using integral
  have eq : (fun i ↦ (z i : K)) = a • (fun i ↦ (x i : K)) := funext coord
  have nz : z ≠ 0 := by
    intro h
    apply nx
    funext i
    apply RingOfIntegers.coe_injective
    have zero : a * (x i : K) = 0 := by rw [← coord, h]; rfl
    exact (mul_eq_zero.mp zero).resolve_left na
  have unitN : 1 ≤ (I.absNorm : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp nI))
  refine ⟨a,z,na,coord,fun v ↦ (pow_le_pow_left₀ (apply_nonneg ..) (size v).le d).trans
    (radius.le.trans (div_le_self (zero_le_one.trans one) unitN)),?_⟩
  have volA : (∏ v : InfinitePlace K, v a ^ v.mult) ≤ C / I.absNorm := by
    calc
      _ ≤ ∏ v : InfinitePlace K, R ^ v.mult := Finset.prod_le_prod₀
        (fun _ _ ↦ by positivity) (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (size v).le _)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, radius]
  have scaled := integralTupleHeight z nz
  rw [eq, Height.mulHeight_smul_eq_mulHeight _ na] at scaled
  simp_rw [coord, map_mul, ← Real.mul_iSup_of_nonneg (apply_nonneg ..), mul_pow] at scaled
  rw [Finset.prod_mul_distrib, ← integralTupleHeight x nx] at scaled
  have content : ((Ideal.span (Set.range z)).absNorm : ℝ) =
      (∏ v : InfinitePlace K, v a ^ v.mult) * I.absNorm := by
    apply mul_left_cancel₀ (Height.mulHeight_pos (fun i ↦ (x i : K))).ne'
    exact scaled.trans (by dsimp [I]; ring)
  rw [content]
  exact (le_div_iff₀ posN).mp volA

end DimensionGrowth
