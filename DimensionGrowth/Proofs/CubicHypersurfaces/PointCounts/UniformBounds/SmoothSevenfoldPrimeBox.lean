/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicGoodReductions
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockIntegralSieve
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A bounded integral model of a smooth cubic sevenfold has both
admissible primes in the prescribed windows. Smoothness at the large
prime supplies all nine effective variables and the original smooth block. -/

public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

private theorem smoothPrime_geometricReduction {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (P : Ideal (𝓞 K)) [P.IsMaximal]
    (keep : ∀ (l : Type) [Field l] [IsAlgClosed l] (ρ : 𝓞 K →+* l), RingHom.ker ρ=P → singularCone (map ρ F)⊆{0}) :
    letI := Ideal.Quotient.field P
    singularCone (geometric (map (Ideal.Quotient.mk P) F))⊆{0} := by
  let _ := Ideal.Quotient.field P
  let k := 𝓞 K ⧸ P
  let ι := algebraMap k (Alg k)
  let red := Ideal.Quotient.mk P
  have ker : RingHom.ker (ι.comp red)=P := by
    ext x
    change ι (red x)=0 ↔ x∈P
    rw [map_eq_zero,Ideal.Quotient.eq_zero_iff_mem]
  change singularCone (map ι (map red F))⊆{0}
  rw [MvPolynomial.map_map]
  exact keep (Alg k) (ι.comp red) ker

theorem smoothSevenfold_integralLarge (good : Claim.goodReduction) (weil : Claim.smoothLeadingFormSum)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (F : Poly (𝓞 K) 9), F.IsHomogeneous 3 →
      (∀ d,integralWidth (F.coeff d:K) (B^A)) →
      singularCone (geometric (map (algebraMap (𝓞 K) K) F))⊆{0} →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (C*B^(7:ℝ)) := by
  obtain ⟨c,cp,B₁,sieve⟩ := smoothBlock_goodPrimeZeroBox weil K 9 0 (2/9) (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨B₂,primes⟩ := smoothCubic_integralGoodPrime good K 9 A (7/9) hA (by norm_num)
  obtain ⟨B₃,size⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/9)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<11/9)).eventually_gt_atTop ((3:ℝ)^finrank ℚ K))
  refine ⟨c,cp,max (max 1 B₁) (max B₂ B₃),?_⟩
  intro B high F hom coeff smooth
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨one,time₁⟩ := max_le_iff.mp early
  obtain ⟨time₂,time₃⟩ := max_le_iff.mp late
  obtain ⟨sep,large⟩ := size B time₃
  have bp := zero_lt_one.trans_le one
  obtain ⟨P,small,_,keepP⟩ := primes B time₂ (B^(7/9:ℝ)) le_rfl F hom.totalDegree_le coeff smooth
  obtain ⟨Q,big,_,keepQ⟩ := primes B time₂ (B^(11/9:ℝ))
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) F hom.totalDegree_le coeff smooth
  have apart : Q.asIdeal≠P.asIdeal := by
    intro eq
    have clash := big.2.2.1.trans (eq ▸ small.2.2.2)
    have lt : 2*B^(7/9:ℝ)<B^(11/9:ℝ) := calc
      _ < B^(4/9:ℝ)*B^(7/9:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
      _ = _ := by rw [←Real.rpow_add bp];norm_num
    exact lt.not_ge clash
  let : P.asIdeal.IsMaximal := small.2.1.isMaximal small.1
  let : Q.asIdeal.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field P.asIdeal
  let _ := Ideal.Quotient.field Q.asIdeal
  let k := 𝓞 K ⧸ Q.asIdeal
  let red := Ideal.Quotient.mk Q.asIdeal
  let G := map red F
  have sg : singularCone (geometric G)⊆{0} := smoothPrime_geometricReduction F _ keepQ
  have nz := smoothCubic_nonzero (smoothPrime_geometricReduction F _ keepP)
  have char : 3<ringChar k := shiftPrime_largeCharacteristic K large big red Ideal.mk_ker
  have nchar (i : ℕ) (pos : 0 < i) (le : i≤3) : (i:k)≠0 := fun zero ↦
    (le.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp zero))
  have rank : effective G=9 := smoothCubic_fullEffective (hom.map red)
    (by simpa using nchar 2 (by decide) (by decide)) (by simpa using nchar 3 (by decide) (by decide)) sg
  have ns : freezeTrailing (m:=9) (0:Vec k 0) G≠0 := by rw [freezeEmptyBlock];exact smoothCubic_nonzero sg
  have ss : singularCone (geometric (freezeTrailing (m:=9) (0:Vec k 0) G))⊆{0} := by rw [freezeEmptyBlock];exact sg
  have pwin : P.asIdeal∈primeDyad K (B^(1-2/9:ℝ)) := by norm_num;exact small
  have qwin : Q.asIdeal∈primeDyad K (B^(1+2/9:ℝ)) := by norm_num;exact big
  have bound := sieve B time₁ P.asIdeal Q.asIdeal pwin qwin apart F hom nz char
    (show 2≤(2/9:ℝ)*effective G by rw [rank];norm_num) ns ss
  simpa only [Nat.reduceAdd,Nat.cast_ofNat,show (9:ℝ)-2=7 by norm_num] using bound

end DimensionGrowth
