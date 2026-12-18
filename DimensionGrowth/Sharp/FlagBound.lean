/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagPrimeBoxes
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleZeroBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftBudget

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagBoxCorrelation
public import DimensionGrowth.Sharp.FlagRows
import Mathlib.Tactic

/-! Exact endpoint. Adapted from PositiveFlagBoxCorrelation. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpFlag

theorem bound (K : Type) [Field K] [NumberField K] (n s b p₀ : ℕ)
    (hn : 10 ≤ n) (A W C Cₗ U : ℝ) (one : 1 ≤ A) (outer : 1 ≤ W) (hc : 1 ≤ C)
    (ordinary : 0 ≤ U) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2 ≤ B →
      ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)), PositiveFlagBox F H s B A →
        let g := map (algebraMap (𝓞 K) K) F
        shortFree g (A*B) → ∀ (I J : Ideal (𝓞 K)) (primes : PrimeBox F H B A W C Cₗ b p₀ I J),
          positiveFlagOffVertexAverage F H I J B W U 0 b primes.large →
          CardBound (zeroBox g B) (c*B^((n:ℝ)-2+0)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨V,hV,B₁,difference⟩ := fifthScaleDifference_inShiftPool K n basis W outer
  obtain ⟨m,mp,B₂,discard⟩ := Result.cubicZeroShift K n hn A W C U one outer hc ordinary
  obtain ⟨d,B₃,dp,recover⟩ := fifthScaleZeroBox_from_centered K n b (by omega) W outer
  let a := Real.sqrt (V*m)
  refine ⟨a+d,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) dp,max (max B₁ B₂) B₃,?_⟩
  intro B high two F H data g free I J primes regular
  have hp := primes.large
  let : J.IsMaximal := hp.2.1.isMaximal hp.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient hp.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let φ := Ideal.Quotient.mk J
  have ker : RingHom.ker φ=J := Ideal.mk_ker
  have geo := (primes.reduction (𝓞 K ⧸ J) φ ker).2.1
  obtain ⟨early,h₃⟩ := max_le_iff.mp high
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp early
  let L := B^(1/5:ℝ)
  let E := sectionVertexSpace g H
  obtain ⟨O,adm,w,f,range,values,inside,support,off⟩ := regular
  obtain ⟨D,_,subset,bound⟩ := difference B h₁ I primes.small
  have degree : (map (Ideal.Quotient.mk I) F).totalDegree ≤ 3 :=
    ((IsHomogeneous.of_map RingOfIntegers.coe_injective data.geo.1).map _).totalDegree_le
  have rep (x) : ∃ z : ℝ, 0≤z ∧ z≤1 ∧ f x=z*integralCentered F J x := by
    simp only [values,centered_reduction_re]
    split
    · exact ⟨w x,(range x).1,(range x).2,rfl⟩
    · exact ⟨0,le_rfl,zero_le_one,by simp⟩
  have supp (x) (hx : x∈f.support) : x ∈ physicalShiftBox K n (W*B) :=
    ⟨fun i ↦ (support x hx i).1,fun i ↦ (support x hx i).2⟩
  have totals := discard B h₂ F E data.geo data.coeff free I primes.small J hp primes.distinct geo
    primes.count f rep supp (by simpa only [add_zero] using off)
  let total := (∑ h ∈ D, |finiteShiftPair f f h|)/L^n
  have avg : total ≤ m*B^((n:ℝ)-16/5+2*(0:ℝ)) := by
    simpa only [mul_zero,add_zero] using totals.2 D subset
  let smallLocus := {x : Vec (𝓞 K) n | eval x F∈I}
  let signed := ∑ x∈f.support, smallLocus.indicator (fun y ↦ f y) x
  have diff : |signed|^2 ≤ V*B^((n:ℝ)-4/5)*total := bound F f primes.polynomial degree support
  have bp : 0 < B := by linarith
  have signedBound := fifthScaleDifference_count bp (zero_le_one.trans hV) mp.le diff avg
  have points := recover B h₃ I J primes.small hp F _ O primes.polynomial degree geo adm w f range values inside support
  apply points.weaken
  change |signed|+d*B^((n:ℝ)-2) ≤ (a+d)*B^((n:ℝ)-2+0)
  rw [add_mul]
  exact add_le_add signedBound (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) dp.le)

theorem combine (opposite : Claim.fullOppositeRows) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n s b : ℕ) (hn : 10≤n) (hs : 9≤s) (fit : s ≤ n)
    (Cₗ : ℝ) : ∃ W ≥ (1:ℝ), ∀ A C : ℝ, 1≤A → 1≤C →
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2 ≤ B →
      ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)), PositiveFlagBox F H s B A →
        let g := map (algebraMap (𝓞 K) K) F
        shortFree g (A*B) → ∀ (I J : Ideal (𝓞 K)), PrimeBox F H B A W C Cₗ b 3 I J →
          CardBound (zeroBox g B) (c*B^((n:ℝ)-2+0)) := by
  obtain ⟨W,hw,U,hu,B₁,regular⟩ := ordinaryAverages opposite budget K n s b hs fit Cₗ
  refine ⟨W,hw,?_⟩
  intro A C ha hc
  obtain ⟨c,cp,B₂,count⟩ := bound K n s b 3 hn A W C Cₗ U ha hw hc hu
  refine ⟨c,cp,max B₁ B₂,?_⟩
  intro B high two F H data g free I J primes
  obtain ⟨early,late⟩ := max_le_iff.mp high
  exact count B late two F H data free I J primes (regular B early two F H A C data I J primes 0 le_rfl)

end DimensionGrowth.SharpFlag
