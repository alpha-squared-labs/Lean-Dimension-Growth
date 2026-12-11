/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothFiveStratum
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSurfaceStratum
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarPointwiseRows

/-! Reduction of `Claim.fourPolarRows` to the ternary per-displacement estimate, including
the geometric choice of stratum and membership in its counted support. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- Pointwise bounds for the specified indices of the original displacement table. -/
def FourPolarSliceBoundsFor {m : ℕ} (row : Fin m → Fin 4) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ) (A η : ℝ), 10≤n → n=b+6 → 1≤A → 0<η →
    ∃ U W B₀ : ℝ, ∀ B ≥ B₀, ∀ F : Poly (𝓞 K) n,
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → singularCodim f 4 → n-effective f<b → shortFree f (A*B) →
      largeCoefficients f (A*B^(19/25:ℝ)) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤B^W ∧
        ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))),
          J.absNorm.Prime → J≠I → z∉J →
          letI : J.IsMaximal := big.2.1.isMaximal big.1
          letI := Ideal.Quotient.field J
          let ρ := Ideal.Quotient.mk J
          let G := map ρ F
          geoForm 3 G → polarDisplacementSpecializes (geometric f) (geometric G) →
          effective G=effective f → affineDim (singularCone (geometric G))=affineDim (singularCone (geometric f)) →
          ∀ h∈shiftPool (K:=K) n I B, h≠0 → preservesPolarShift K F h J → 1<(hessian G (ρ ∘ h)).rank →
            let v := algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J)) ∘ (ρ ∘ h)
            ¬fourPolarSliceGeometry (geometric G) b v 0 →
            ∀ i : Fin m, fourPolarSliceGeometry (geometric G) b v (row i) →
              |corr F J B h|≤U*B^((n:ℝ)-(![16/5,3,13/5,11/5,2]:Vec ℝ 5) (row i).castSucc+η)

abbrev FourPolarHigherSliceBounds : Prop := FourPolarSliceBoundsFor (fun i : Fin 3 ↦ i.succ)

/-- The rows at indices two and three use the four-variable surface and the ternary curve. -/
abbrev FourPolarLastTwoSliceBounds : Prop := FourPolarSliceBoundsFor (fun i : Fin 2 ↦ i.succ.succ)

/-- The ternary curve at index three is the remaining pointwise estimate. -/
abbrev FourPolarTernarySliceBound : Prop := FourPolarSliceBoundsFor (fun i : Fin 1 ↦ i.succ.succ.succ)

/-- The independent pointwise task for `Claim.fourPolarRows` now has three rows.
The geometric rank-two and exceptional midpoint cases are sent to
the existing arithmetic counts at precisely the same prime. -/
theorem fourPolarPointwise_of_higherSlices (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (slice : Claim.polarSlice)
    (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (higher : FourPolarHigherSliceBounds) : FourPolarPointwiseRows := by
  intro K _ _ n b A η hn ambient ao loss
  obtain ⟨C,cp,B₁,first⟩ := fourPolar_firstRow sections marmon slice weil budget K n b ambient
  obtain ⟨U,W,B₂,rest⟩ := higher K n b A η hn ambient ao loss
  refine ⟨max C U,W,max 4 (max B₁ B₂),?_⟩
  intro B high F f geo cod vertex free coef
  obtain ⟨bigB,h₁,h₂⟩ := (max_le_iff.mp high).imp_right max_le_iff.mp
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨z,nz,norm,rows⟩ := rest B h₂ F geo cod vertex free coef
  refine ⟨z,nz,norm,?_⟩
  intro I J small big prime distinct avoid
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  let ι := algebraMap k (Alg k)
  intro ρ G φ red strata active preserved h inside nh passing rank
  let H := geometric G
  let v := ι ∘ (ρ ∘ h)
  obtain ⟨e,sd,count⟩ := cod
  have size : dimAtMost (singularCone H) (b+1:ℕ) := Or.inr ⟨e,preserved.trans sd,by omega⟩
  by_cases smooth : fourPolarSliceGeometry H b v 0
  · refine ⟨0,Or.inl (Set.mem_univ _),?_⟩
    change |corr F J B h|≤max C U*B^((n:ℝ)-16/5+η)
    have bound := first B h₁ I J small big prime distinct.symm F
      (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1) size h inside smooth
    exact bound.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by linarith)) cp).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _)))
  have card : Fintype.card k=J.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have ch : ringChar k=Fintype.card k := ringChar.eq_iff.mpr
    ((CharP.charP_iff_prime_eq_zero (card.symm ▸ prime)).mpr (Nat.cast_card_eq_zero k))
  have four : (4:ℝ)≤J.absNorm := bigB.trans (((Real.rpow_one B).ge.trans
    (Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (1:ℝ)≤6/5))).trans big.2.2.1)
  have char : 3<ringChar (Alg k) := by
    rw [←Algebra.ringChar_eq k (Alg k),ch,card]
    have lower : 4≤J.absNorm := by exact_mod_cast four
    omega
  have nonzero (j : ℕ) (pos : 0<j) (small : j≤3) : (j:Alg k)≠0 := fun zero ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec (Alg k) j).mp zero))
  let _ : NeZero (2:Alg k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let _ : NeZero (3:Alg k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  have rankG : 2≤(hessian H v).rank := by
    change 2≤(hessian (geometric G) (extendVec ι (ρ ∘ h))).rank
    rw [geometricHessian_rank]
    exact rank
  obtain ⟨i,shape,support⟩ := fourPolar_selectSliceGeometry (red.1.map _) ambient size v rankG
  have image : map φ F=H := by change map (ι.comp ρ) F=map ι (map ρ F);rw [MvPolynomial.map_map]
  have counted : geomGrid (fourPolarGeometricSets H b i) (ρ ∘ h) ∨ h∈fourPolarArithmeticShifts F I J B b φ i := by
    rcases support with base | ⟨idx,hT⟩ | ⟨idx,van,two⟩
    · exact Or.inl base
    · apply Or.inr
      rw [fourPolarArithmeticShifts,ite_eq_left idx]
      exact ⟨inside,passing,image ▸ hT⟩
    · apply Or.inr
      rw [fourPolarArithmeticShifts,ite_eq_right (by omega),ite_eq_left idx]
      exact ⟨inside,passing,image ▸ van,image ▸ two.le⟩
  cases i using Fin.cases with
  | zero => exact (smooth shape).elim
  | succ i =>
    have bound := rows I J small big prime distinct avoid red strata active preserved h inside nh passing rank smooth i shape
    exact ⟨i.succ,counted,bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))⟩

/-- Two remaining estimates on the original displacement, at one and the same prime,
suffice for all four retained rows. -/
theorem fourPolarPointwise_of_lastTwoSlices (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (slice : Claim.polarSlice)
    (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (last : FourPolarLastTwoSliceBounds) : FourPolarPointwiseRows := by
  apply fourPolarPointwise_of_higherSlices sections marmon slice weil budget
  intro K _ _ n b A η hn ambient ao loss
  obtain ⟨C,cp,B₁,second⟩ := fourPolar_secondRow sections marmon slice weil budget K n b ambient
  obtain ⟨U,W,B₂,rest⟩ := last K n b A η hn ambient ao loss
  refine ⟨max C U,W,max 1 (max B₁ B₂),?_⟩
  intro B high F f geo cod vertex free coef
  obtain ⟨bo,h₁,h₂⟩ := (max_le_iff.mp high).imp_right max_le_iff.mp
  have bp := zero_lt_one.trans_le bo
  obtain ⟨z,nz,norm,rows⟩ := rest B h₂ F geo cod vertex free coef
  refine ⟨z,nz,norm,?_⟩
  intro I J small big prime distinct avoid
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro ρ G red strata active preserved h inside nh passing rank v skip i shape
  cases i using Fin.cases with
  | zero =>
    obtain ⟨e,sd,count⟩ := cod
    have size : dimAtMost (singularCone (geometric G)) (b+1:ℕ) := Or.inr ⟨e,preserved.trans sd,by omega⟩
    have bound := second B h₁ I J small big prime distinct.symm F
      (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1) size h inside shape
    change |corr F J B h|≤max C U*B^((n:ℝ)-3+η)
    exact bound.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by linarith)) cp).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _)))
  | succ i =>
    have bound := rows I J small big prime distinct avoid red strata active preserved h inside nh passing rank skip i shape
    exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))

/-- The ternary curve stratum alone supplies the remaining original per-shift
estimate for the retained displacement table. -/
theorem fourPolarPointwise_of_ternarySlice (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (slice : Claim.polarSlice)
    (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (last : FourPolarTernarySliceBound) : FourPolarPointwiseRows := by
  apply fourPolarPointwise_of_lastTwoSlices sections marmon slice weil budget
  intro K _ _ n b A η hn ambient ao loss
  obtain ⟨C,cp,B₁,third⟩ := fourPolar_thirdRow sections marmon weil budget K n b ambient
  obtain ⟨U,W,B₂,rest⟩ := last K n b A η hn ambient ao loss
  refine ⟨max C U,W,max 1 (max B₁ B₂),?_⟩
  intro B high F f geo cod vertex free coef
  obtain ⟨bo,h₁,h₂⟩ := (max_le_iff.mp high).imp_right max_le_iff.mp
  have bp := zero_lt_one.trans_le bo
  obtain ⟨z,nz,norm,rows⟩ := rest B h₂ F geo cod vertex free coef
  refine ⟨z,nz,norm,?_⟩
  intro I J small big prime distinct avoid
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro ρ G red strata active preserved h inside nh passing rank v skip i shape
  cases i using Fin.cases with
  | zero =>
    obtain ⟨e,sd,count⟩ := cod
    have size : dimAtMost (singularCone (geometric G)) (b+1:ℕ) := Or.inr ⟨e,preserved.trans sd,by omega⟩
    have bound := third B h₁ I J small big prime distinct.symm F
      (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1) size h inside shape
    change |corr F J B h|≤max C U*B^((n:ℝ)-13/5+η)
    exact bound.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by linarith)) cp).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _)))
  | succ i =>
    have bound := rows I J small big prime distinct avoid red strata active preserved h inside nh passing rank skip i shape
    exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))

end DimensionGrowth
