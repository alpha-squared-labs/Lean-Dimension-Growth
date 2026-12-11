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

/-! Recover the original points from the correlations off the saturated
section vertex. The diagonal, false memberships and the endpoint loss
are included with the same two primes and the same finite real weight. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The finite weight and the open witnessing the off-vertex mean. The
condition uses the actual integral shifts and leaves the weight on the
original relative box equal to the centered indicator. -/
@[expose] def positiveFlagOffVertexAverage {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (I J : Ideal (𝓞 K))
    (B W c η : ℝ) (b : ℕ) (inJ : J ∈ primeDyad K (B^(6/5:ℝ))) : Prop :=
  letI : J.IsMaximal := inJ.2.1.isMaximal inJ.1
  letI := Ideal.Quotient.field J
  letI := Ring.HasFiniteQuotients.finiteQuotient inJ.1
  letI := Fintype.ofFinite (𝓞 K ⧸ J)
  let φ := Ideal.Quotient.mk J
  let F₀ := map φ F
  let E := sectionVertexSpace (map (algebraMap (𝓞 K) K) F) H
  ∃ O : Set (Vec (Alg (𝓞 K ⧸ J)) n), admissibleOpen (integralPlaneReduction H ((algebraMap _ _).comp φ)) O b ∧
    let g := fun x : Vec (𝓞 K) n ↦ (centered F₀ {y | geomGrid O y} (φ ∘ x)).re
    ∃ (w : Vec (𝓞 K) n → ℝ) (f : Vec (𝓞 K) n →₀ ℝ), (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ x, f x=w x*g x) ∧ (∀ x, (∀ i, integralWidth (x i:K) B) → f x=g x) ∧
      (∀ x∈f.support, ∀ i, integralWidth (x i:K) (W*B)) ∧
      ∀ D : Finset (Vec (𝓞 K) n), (D : Set _) ⊆ shiftPool n I B → (∀ h∈D, ¬inReduction E J h) →
        (∑ h ∈ D, |finiteShiftPair f f h|)/(B^(1/5:ℝ))^n ≤ c*B^((n:ℝ)-16/5+η)

theorem positiveFlag_box_of_offVertexAverage (K : Type) [Field K] [NumberField K] (n s b p₀ : ℕ)
    (hn : 10 ≤ n) (A W C Cₗ U η : ℝ) (one : 1 ≤ A) (outer : 1 ≤ W) (hc : 1 ≤ C)
    (ordinary : 0 ≤ U) (pos : 0 < η) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2 ≤ B →
      ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)), PositiveFlagBox F H s B A →
        let g := map (algebraMap (𝓞 K) K) F
        shortFree g (A*B) → ∀ (I J : Ideal (𝓞 K)) (primes : PositiveFlagPrimeBox F H B A W C Cₗ b p₀ I J),
          positiveFlagOffVertexAverage F H I J B W U (2*η) b primes.large →
          CardBound (zeroBox g B) (c*B^((n:ℝ)-2+η)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨V,hV,B₁,difference⟩ := fifthScaleDifference_inShiftPool K n basis W outer
  obtain ⟨m,mp,B₂,discard⟩ := maskedShiftPair_discarded_budget K n hn A W 1 C (2*η) one outer one_pos
    (zero_lt_one.trans_le hc) (by linarith)
  obtain ⟨d,B₃,dp,recover⟩ := fifthScaleZeroBox_from_centered K n b (by omega) W outer
  let a := Real.sqrt (V*(m+U))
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
  have diagonal := (discard B h₂ F E data.geo data.coeff free I primes.small J hp primes.distinct geo
    primes.shifts primes.raw).resolve_left primes.noShortPlane
  have env (x) : |f x| ≤ 1*|integralCentered F J x| := by
    rw [values,one_mul]
    exact centered_reduction_weight_bound J F _ x (w x) (range x).1 (range x).2
  have mask := diagonal f f (fun x hx ↦ ⟨fun i ↦ (support x hx i).1,fun i ↦ (support x hx i).2⟩)
    env env D (fun _ h ↦ subset h)
  have good := off (D.filter (fun h ↦ ¬inReduction E J h))
    (fun _ h ↦ subset (Finset.filter_subset _ _ h)) (fun _ h ↦ (Finset.mem_filter.mp h).2)
  let total := (∑ h ∈ D, |finiteShiftPair f f h|)/L^n
  have avg : total ≤ (m+U)*B^((n:ℝ)-16/5+2*η) := by
    rw [zpow_neg,zpow_natCast,←div_eq_inv_mul] at mask
    have sum := Finset.sum_filter_add_sum_filter_not D (inReduction E J) (fun h ↦ |finiteShiftPair f f h|)
    change (∑ h ∈ D, |finiteShiftPair f f h|)/L^n ≤ _
    rw [←sum,add_div,add_mul]
    exact add_le_add mask good
  let smallLocus := {x : Vec (𝓞 K) n | eval x F∈I}
  let signed := ∑ x∈f.support, smallLocus.indicator (fun y ↦ f y) x
  have diff : |signed|^2 ≤ V*B^((n:ℝ)-4/5)*total := bound F f primes.polynomial degree support
  have bp : 0 < B := by linarith
  have signedBound := fifthScaleDifference_count bp (zero_le_one.trans hV) (add_nonneg mp.le ordinary) diff avg
  have points := recover B h₃ I J primes.small hp F _ O primes.polynomial degree geo adm w f range values inside support
  apply points.weaken
  change |signed|+d*B^((n:ℝ)-2) ≤ (a+d)*B^((n:ℝ)-2+η)
  rw [add_mul]
  exact add_le_add signedBound (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) dp.le)

/-- It suffices to bound the ordinary displacements on one endpoint open,
with one finite weight. An arbitrarily small loss before differencing
has half that size in the final point count. -/
theorem largeQuadricSpan_of_offVertexAverages (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (sectionBound : Claim.invariantVertexSmallHeight) (select : Claim.onePrimeForShifts)
    (rows : Claim.quadricLocalRows) (pair : Claim.twoShortDirections)
    (regular : ∀ (K : Type) [Field K] [NumberField K] (n s : ℕ), 10 ≤ s → s ≤ n →
      ∀ A ≥ (1:ℝ), ∀ (Cₗ : ℝ) (b : ℕ), ∃ W ≥ (1:ℝ), ∃ p₀ : ℕ, ∀ C ≥ (1:ℝ), ∃ R ≥ (1:ℝ),
        ∀ δ > (0:ℝ), ∃ U ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2 ≤ B →
          ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)), PositiveFlagBox F H s B A →
            shortFree (map (algebraMap (𝓞 K) K) F) (R*B) →
            ∀ (I J : Ideal (𝓞 K)) (p : PositiveFlagPrimeBox F H B A W C Cₗ b p₀ I J),
              positiveFlagOffVertexAverage F H I J B W U δ b p.large) : Claim.largeQuadricSpan := by
  apply largeQuadricSpan_of_primeBoxes ind strong flags sectionBound select rows pair
  intro K _ _ n s hs fit A one Cₗ b
  obtain ⟨W,outer,p₀,choose⟩ := regular K n s hs fit A one Cₗ b
  refine ⟨W,outer,p₀,?_⟩
  intro C hC
  obtain ⟨R,hR,available⟩ := choose C hC
  refine ⟨max A R,one.trans (le_max_left ..),?_⟩
  intro η pos
  obtain ⟨U,ordinary,B₁,test⟩ := available (2*η) (by linarith)
  obtain ⟨c,cp,B₂,box⟩ := positiveFlag_box_of_offVertexAverage K n s b p₀ (hs.trans fit) A W C Cₗ U η
    one outer hC ordinary pos
  refine ⟨c,cp,max B₁ B₂,?_⟩
  intro B high two F H data g free I J prime
  have shrink (t : ℝ) (ht : t ≤ max A R) : shortFree g (t*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right ht (by linarith))⟩
  exact box B ((le_max_right ..).trans high) two F H data (shrink A (le_max_left ..)) I J prime
    (test B ((le_max_left ..).trans high) two F H data (shrink R (le_max_right ..)) I J prime)

end DimensionGrowth
