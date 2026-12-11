/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockReductionCertificate
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockIntegralSieve
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choose both primes in the count using smooth cubic slices from the same bounded integral model
while preserving the eight-variable coordinate section and the rank of
the full cubic. -/

public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

/-- The original box bound with a fixed smooth eight-variable block,
ten effective variables and integral coefficients of polynomial width. -/
theorem largeCodimension_integralBlock (good : Claim.goodReduction) (weil : Claim.smoothLeadingFormSum)
    (K : Type) [Field K] [NumberField K] (s : ℕ) (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (F : Poly (𝓞 K) (8+s)), F.IsHomogeneous 3 →
      (∀ d,integralWidth (F.coeff d:K) (B^A)) →
      let f := map (algebraMap (𝓞 K) K) F
      10≤effective f → singularCone (geometric (freezeTrailing (0:Vec K s) f))⊆{0} →
      CardBound (zeroBox f B) (C*B^(((8+s:ℕ):ℝ)-2)) := by
  obtain ⟨c,cp,B₁,sieve⟩ := smoothBlock_goodPrimeZeroBox weil K 8 s (1/5) (Or.inl ⟨by decide,rfl⟩)
  obtain ⟨D,cert⟩ := smoothBlock_reductionCertificate K 8 s
  let H := max 1 (A*D)
  obtain ⟨_,B₂,choose⟩ := good.2 K 0 H (4/5) (le_max_left ..) (by norm_num)
  obtain ⟨B₃,size⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((3:ℝ)^finrank ℚ K))
  refine ⟨c,cp,max (max 2 B₁) (max B₂ B₃),?_⟩
  intro B high F hom width f active smooth
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨two,time₁⟩ := max_le_iff.mp early
  obtain ⟨time₂,time₃⟩ := max_le_iff.mp late
  obtain ⟨sep,large⟩ := size B time₃
  have one : 1≤B := by linarith
  have bp : 0<B := zero_lt_one.trans_le one
  have hT : 2≤B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one hA)
  obtain ⟨z,nz,sz,keep⟩ := cert (B^A) hT F hom.totalDegree_le width smooth
  let S : Finset (𝓞 K) := {z}
  have budget : (S.card:ℝ)≤H := by simp only [S,Finset.card_singleton,Nat.cast_one];exact le_max_left ..
  have norm (u) (hu : u∈S) : u≠0 ∧ |(Algebra.norm ℚ (u:K):ℚ)|≤B^H := by
    obtain rfl : u=z := Finset.mem_singleton.mp hu
    refine ⟨nz,?_⟩
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at sz
    exact sz.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))
  obtain ⟨P,small,_,avoidP⟩ := (choose B time₂).2 S (B^(4/5:ℝ)) budget le_rfl norm
  obtain ⟨Q,big,_,avoidQ⟩ := (choose B time₂).2 S (B^(6/5:ℝ)) budget (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) norm
  have apart : Q≠P := by
    rintro rfl
    have clash := big.2.2.1.trans small.2.2.2
    have lt : 2*B^(4/5:ℝ)<B^(6/5:ℝ) := calc
      _ < B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
      _ = _ := by rw [←Real.rpow_add bp];norm_num
    exact lt.not_ge clash
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field Q
  let k := 𝓞 K ⧸ Q
  let red := Ideal.Quotient.mk Q
  have keptP := keep (𝓞 K ⧸ P) (Ideal.Quotient.mk P)
    (fun hit ↦ avoidP z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit))
  have keptQ := keep k red (fun hit ↦ avoidQ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit))
  have nzP : map (Ideal.Quotient.mk P) F≠0 := fun zero ↦
    smoothCubic_nonzero keptP.2 (by rw [zero,map_zero])
  have char : 3<ringChar k := shiftPrime_largeCharacteristic K large big red Ideal.mk_ker
  have expense : 2≤(1/5:ℝ)*effective (map red F) := by
    rw [keptQ.1]
    exact (by norm_num : (2:ℝ)=(1/5)*(10:ℕ)).le.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr active) (by norm_num))
  have pwin : P∈primeDyad K (B^(1-1/5:ℝ)) := by norm_num;exact small
  have qwin : Q∈primeDyad K (B^(1+1/5:ℝ)) := by norm_num;exact big
  exact sieve B time₁ P Q pwin qwin apart F hom nzP char expense (smoothCubic_nonzero keptQ.2) keptQ.2

end DimensionGrowth
