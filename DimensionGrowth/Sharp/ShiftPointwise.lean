/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothFiveStratum
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSurfaceStratum
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarPointwiseRows

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarHigherPointwise
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveStratum
public import DimensionGrowth.Sharp.Statements
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FourPolarHigherPointwise. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpShift


def failed {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (I J : Ideal (𝓞 K)) (B : ℝ) :=
  {h ∈ shiftPool (K:=K) n I B | h≠0 ∧ ¬preservesPolarShift K F h J}

def Table (omitArithmetic : Bool) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ) (A : ℝ), 10≤n → n=b+6 → 1≤A → sharpHypersurfaceAt K (n-3) 3 →
    ∃ U W B₀ : ℝ, ∀ B ≥ B₀, ∀ F : Poly (𝓞 K) n,
      let f := map (algebraMap (𝓞 K) K) F
      let L := B^(1/5:ℝ)
      geoForm 3 f → singularCodim f 4 → n-effective f<b → shortFree f (A*B) →
      largeCoefficients f (A*B^(19/25:ℝ)) →
      CardBound (zeroBox f B) (U*B^((n:ℝ)-2+0)) ∨
      ∃ I ∈ primeDyad K (B^(4/5:ℝ)), ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤B^W ∧
        ∀ J, ∀ big : J∈primeDyad K (B^(6/5:ℝ)), J.absNorm.Prime → J≠I → z∉J →
          letI : J.IsMaximal := big.2.1.isMaximal big.1
          letI := Ideal.Quotient.field J
          let ρ := Ideal.Quotient.mk J
          let G := map ρ F
          geoForm 3 G → polarDisplacementSpecializes (geometric f) (geometric G) →
          ∃ groups : Fin 4 → Set (Vec (𝓞 K) n),
            (∀ h∈shiftPool (K:=K) n I B, h≠0 →
              1<(hessian G (ρ ∘ h)).rank → ∃ i, h∈groups i) ∧
            ∀ i, CardBound (if omitArithmetic then (groups i \ failed F I J B) \ fourPolarArithmeticShifts F I J B b
                ((algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J))).comp ρ) i else groups i \ failed F I J B)
              (U*L^((n:ℝ)-(![0,1,3,5,6]:Vec ℝ 5) i.castSucc+0)) ∧
              ∀ h∈groups i, |corr F J B h| ≤ U*B^((n:ℝ)-(![16/5,3,13/5,11/5,2]:Vec ℝ 5) i.castSucc+0)

def Pointwise : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ) (A : ℝ), 10≤n → n=b+6 → 1≤A →
    ∃ U W B₀ : ℝ, ∀ B ≥ B₀, ∀ (F : Poly (𝓞 K) n),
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
          let φ := (algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J))).comp ρ
          geoForm 3 G → polarDisplacementSpecializes (geometric f) (geometric G) →
          effective G=effective f → affineDim (singularCone (geometric G))=affineDim (singularCone (geometric f)) →
          ∀ h∈shiftPool (K:=K) n I B, h≠0 → 1<(hessian G (ρ ∘ h)).rank →
            ∃ i : Fin 4, (geomGrid (fourPolarGeometricSets (geometric G) b i) (ρ ∘ h) ∨
              h∈fourPolarArithmeticShifts F I J B b φ i ∨ h ∈ failed F I J B) ∧
              |corr F J B h|≤U*B^((n:ℝ)-(![16/5,3,13/5,11/5,2]:Vec ℝ 5) i.castSucc+0)

theorem pointwise (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (slice : Claim.polarSlice)
    (top : Claim.topDegreeTwists) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) : Pointwise := by
  intro K _ _ n b A hn ambient ao
  obtain ⟨c₁,_,B₁,first⟩ := fourPolar_firstRow sections marmon slice weil budget K n b ambient
  obtain ⟨c₂,_,B₂,second⟩ := fourPolar_secondRow sections marmon slice weil budget K n b ambient
  obtain ⟨c₃,_,B₃,third⟩ := fourPolar_thirdRow sections marmon weil budget K n b ambient
  obtain ⟨c₄,_,B₄,fourth⟩ := fourPolar_fourthRow top weil budget K n b ambient
  let C := max (max c₁ c₂) (max c₃ c₄)
  refine ⟨C,0,max 4 (max (max B₁ B₂) (max B₃ B₄)),?_⟩
  intro B high F f geo cod vertex free coeff
  obtain ⟨bigB,early,late⟩ := (max_le_iff.mp high).imp_right max_le_iff.mp
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp early
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp late
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  refine ⟨1,one_ne_zero,by simp,?_⟩
  intro I J small big prime distinct avoid
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  let ι := algebraMap k (Alg k)
  intro ρ G φ red strata active preserved h inside nh rank
  let H := geometric G
  let v := ι ∘ (ρ ∘ h)
  obtain ⟨e,sd,count⟩ := cod
  have size : dimAtMost (singularCone H) (b+1:ℕ) := Or.inr ⟨e,preserved.trans sd,by omega⟩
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

  refine ⟨i,?_,?_⟩
  · by_cases passing : preservesPolarShift K F h J
    · apply Or.imp_right (fun paid ↦ Or.inl paid)
      rcases support with base | ⟨idx,hT⟩ | ⟨idx,van,two⟩
      · exact Or.inl base
      · apply Or.inr
        rw [fourPolarArithmeticShifts,ite_eq_left idx]
        exact ⟨inside,passing,image ▸ hT⟩
      · apply Or.inr
        rw [fourPolarArithmeticShifts,ite_eq_right (by omega),ite_eq_left idx]
        exact ⟨inside,passing,image ▸ van,image ▸ two.le⟩
    · exact Or.inr (Or.inr ⟨inside,nh,passing⟩)
  have hom := IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1
  fin_cases i
  · have h := first B h₁ I J small big prime distinct.symm F hom size h inside shape
    change _ ≤ C*B^((n:ℝ)-16/5+0)
    rw [add_zero]
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) (by positivity))
  · have h := second B h₂ I J small big prime distinct.symm F hom size h inside shape
    change _ ≤ C*B^((n:ℝ)-3+0)
    rw [add_zero]
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) (by positivity))
  · have h := third B h₃ I J small big prime distinct.symm F hom size h inside shape
    change _ ≤ C*B^((n:ℝ)-13/5+0)
    rw [add_zero]
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (by positivity))
  · have h := fourth B h₄ I J small big prime distinct.symm F hom size h inside rank shape
    change _ ≤ C*B^((n:ℝ)-11/5+0)
    rw [add_zero]
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity))

end DimensionGrowth.SharpShift
