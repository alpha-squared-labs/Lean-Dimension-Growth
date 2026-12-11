/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedDegreeSum
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueSumExponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The non-ruled affine slice in the strong coefficient-height cutoff, with the remaining
ordinary conic and cubic estimate as an explicit input. -/

public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- For polynomially bounded integral coefficients, N bounds each
geometrically integral conic and cubic in an ordinary retained class.
All other contributions are summed in the original relative box. -/
theorem CurveCountingInput.strongSlice_of_ordinaryLowCurves (curvesIn : CurveCountingInput) (primes : Claim.primeIdealEstimates)
    (other : Claim.otherPrimesGain) (localGain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] {A c η ζ : ℝ}
    (hA : 1 ≤ A) (hc : 0 < c) (hη : 0 < η) (hz : 0 < ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ V W : ℝ, 0 < V ∧ 0 < W ∧ ∀ᶠ B : ℝ in atTop,
    ∀ f : Poly (𝓞 K) 3, let g := MvPolynomial.map (algebraMap (𝓞 K) K) f
    f.totalDegree = 3 → smoothTop g → ¬ruled (geometric (affineCubicClosure g 1 0)) →
    largeCoefficients g (B^A) → c*B^((19/25:ℝ)*(1-1/10000)) ≤ weightedCoefficientHeight f B →
    ∀ N ≥ (0:ℝ),
    (∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red →
      (Fintype.card k).Prime → B^(9/22:ℝ) ≤ Fintype.card k → (Fintype.card k:ℝ) ≤ 2*B^(9/22:ℝ) →
      let h := MvPolynomial.map red f
      h.totalDegree = 3 → smoothTop h → Irreducible (geometric h) → ∀ r : Vec k 3,
      (retainedClassPoints red f B (B^(3/22-ζ)) r).Nonempty → ordinaryCubicResidue h r →
      ordinaryLowCurveBound red f B (B^(3/22-ζ)) r N) →
    CardBound (zeroBox g B) (V*B^(1+ζ+3*η) + W*B^(10/11+η)*N) := by
  obtain ⟨D,L,C,Q,κ,hD,hL,hC,hQ,costs⟩ := curvesIn.retainedClass_degreeSum other localGain K hA hc hη hz.le loss
  obtain ⟨H,hH,exponents⟩ := retainedClass_powerCosts hD hL hC hQ hη hz.le loss κ
  obtain ⟨R,hR,lines⟩ := affineSurface_repeatedLines_of_curves curvesIn.projective K
  obtain ⟨S,G,hS,hG,reduce⟩ := curvesIn.retainedSurface_goodModels primes K hη hz (by linarith : ζ ≤ 3/22) hA
  let V := S+2*(R+36*H+2*G*H)
  refine ⟨V,72*D,by dsimp [V]; positivity,by positivity,?_⟩
  filter_upwards [costs,reduce,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (9/22:ℝ))).eventually_gt_atTop 5] with B classes avg big large
  intro f g deg sm nr coeff weight N hN low
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  let E := B^(1+ζ+3*η)
  let Z := B^(10/11+η)
  let M := (R+36*H+2*G*H)*E+36*D*Z*N
  have pE : 0 < E := Real.rpow_pos_of_pos bp _
  have pZ : 0 < Z := Real.rpow_pos_of_pos bp _
  have be : B ≤ E := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le one (by linarith))
  have dg : g.totalDegree = 3 := by
    simpa only [g,totalDegree,support_map_of_injective f RingOfIntegers.coe_injective] using deg
  have repeated : CardBound (offRepeatedLifts f B)ᶜ (R*B) := by
    apply integralLifts_count _ (lines g dg sm B big)
    intro x hx
    exact Classical.not_not.mp hx
  have perPrime (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k) (sur : Function.Surjective red)
      (hp : (Fintype.card k).Prime) (lo : B^(9/22:ℝ) ≤ Fintype.card k) (hi : (Fintype.card k:ℝ) ≤ 2*B^(9/22:ℝ))
      (dh : (MvPolynomial.map red f).totalDegree = 3) (sh : smoothTop (MvPolynomial.map red f))
      (ir : Irreducible (geometric (MvPolynomial.map red f)))
      (num : CardBound (surfaceLines (geometric (affineCubicClosure (MvPolynomial.map red f) 1 0))) G) :
      CardBound {x : Vec (𝓞 K) 3 | (eval x f = 0 ∧ ∀ i, integralWidth (x i:K) B) ∧
        retainedTangentAt (RingHom.ker red) f x (B^(3/22-ζ))} M := by
    have card : (RingHom.ker red).absNorm = Fintype.card k := (RingHom.ker red).absNorm_eq_natCard.trans
      ((Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv).trans Nat.card_eq_fintype_card)
    have ch : ringChar k = Fintype.card k := ringChar.eq_iff.mpr
      ((CharP.charP_iff_prime_eq_zero hp).mpr (Nat.cast_card_eq_zero k))
    have char : 5 < ringChar k := ch ▸ (show 5 < Fintype.card k by exact_mod_cast large.trans_le lo)
    let Y := B^(3/22-ζ)
    let O := H*B^(2/11+ζ+3*η)+D*B^(1/11+η)*N
    let X := H*B^(7/22+ζ+3*η)
    have each := classes f deg sm coeff weight k red sur hp char dh ir (card ▸ lo) (card ▸ hi)
    have scale := exponents B big N
    have fibres := retainedClasses_countOn red f B Y (offRepeatedLifts f B)
      (D := G) (O := O) (E := X) (by dsimp [O]; positivity) (by dsimp [X]; positivity) dh num
      (fun r ne ord ↦ ((each r ne).2 ord N hN (low k red sur hp lo hi dh sh ir r ne ord)).weaken scale.2)
      (fun r ne _ ↦ ((each r ne).1).weaken scale.1)
    have total := retainedPrime_powerCost (η := η) (ζ := ζ) one (Nat.cast_nonneg (Fintype.card k)) hi hD.le hH.le hG.le hN
    refine ((repeated.union (fibres.weaken total)).subset ?_).weaken ?_
    · intro x hx
      by_cases off : x ∈ offRepeatedLifts f B
      · exact Or.inr ⟨hx,off⟩
      · exact Or.inl off
    · change R*B + ((36*H+2*G*H)*E + 36*D*Z*N) ≤ M
      dsimp only [M]; linarith [mul_le_mul_of_nonneg_left be hR.le]
  have all := avg f deg sm nr coeff M (by dsimp only [M]; positivity) perPrime
  apply all.weaken
  have short : B^(1+η) ≤ E := Real.rpow_le_rpow_of_exponent_le one (by linarith)
  change S*B^(1+η)+2*M ≤ V*E+72*D*Z*N
  dsimp only [V,M]
  linarith [mul_le_mul_of_nonneg_left short hS.le]

abbrev strongSlice_of_ordinaryLowCurves (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).strongSlice_of_ordinaryLowCurves

end DimensionGrowth
