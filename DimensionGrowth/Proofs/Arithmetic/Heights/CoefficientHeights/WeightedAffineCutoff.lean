/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.WeightedAffineSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCoefficientCutoff

/-! The large-weighted-height case of the ruled affine cubic estimate on any smooth-top affine
cubic. The coefficient ideal in the hypothesis belongs to the original
integral equation. A bounded translation provides the required coefficient
height on the projective model without selecting a prime dilation. -/

public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

/-- A single model keeps all the integral box points at height O_K(B)
and has the coefficient height required by the auxiliary-degree estimate. -/
theorem weightedAffine_dilation (K : Type) [Field K] [NumberField K] :
    ∃ M ≥ (1:ℝ), ∃ s > (0:ℝ), ∀ (g : Poly (𝓞 K) 3) (B : ℝ), 2 ≤ B → g.totalDegree = 3 →
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) g
      smoothTop f → B ≤ weightedCoefficientHeight g B → ∃ (l : K) (nl : l ≠ 0) (a : Vec K 3),
        s*B^(9-3*Real.sqrt 3) ≤ coeffHeight (affineCubicClosure f l a) ∧
        ∀ x ∈ integralBox K 3 B, (dilationPoint a nl x).mulHeight ≤ M*B := by
  classical
  let ξ := (1/40:ℝ)
  obtain ⟨T,V,hV,specialize⟩ := weightedAffine_specialization K 3 (ξ := ξ) (by norm_num [ξ]) (by norm_num [ξ])
  let seed (t : ℤ) (i : Fin 3) := t^(4^i.val)
  obtain ⟨M,hM,choose⟩ := dilationPoint_box_scale K (T.image seed)
  have vp := zero_lt_one.trans_le hV
  refine ⟨M,hM,V⁻¹,inv_pos.mpr vp,?_⟩
  intro g B hB deg f smooth high
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  have same := support_map_of_injective g (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  have degree : f.totalDegree = 3 := by simpa only [f,totalDegree,same] using deg
  obtain ⟨l,nl,scale,_,points⟩ := choose B hB
  obtain ⟨t,ht,retain⟩ := specialize f (l:K) degree (smoothTernaryTop_geo degree smooth).irreducible.ne_zero nl
  let a : Vec K 3 := powerCurve 4 (t:K)
  have coords : (fun i ↦ (seed t i:K)) = a := funext fun i ↦ by simp only [seed,a,powerCurve,Int.cast_pow]
  refine ⟨l,nl,a,?_,fun x hx ↦ coords ▸ points _ (Finset.mem_image_of_mem seed ht) x hx⟩
  let Y := dilationCoefficientPair f (l:K) (fun e : g.support ↦ e.val)
  have pair : B^4 ≤ Height.mulHeight Y := calc
    B^4 = B^3*B := pow_succ B 3
    _ ≤ B^3*weightedCoefficientHeight g B := mul_le_mul_of_nonneg_left high (pow_nonneg bp.le _)
    _ ≤ _ := weightedCoefficientHeight_dilation g deg B unit l scale
  have root : (17/10:ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have exponent : 9-3*Real.sqrt 3 ≤ 4*(1-ξ) := by dsimp [ξ]; linarith
  have bound := retain g.support (fun e ↦ e.val) (fun e ↦ same.symm ▸ e.property)
  have le : B^(9-3*Real.sqrt 3) ≤ V*coeffHeight (affineCubicClosure f (l:K) a) := calc
    _ ≤ B^(4*(1-ξ)) := Real.rpow_le_rpow_of_exponent_le unit exponent
    _ = (B^4)^(1-ξ) := by rw [Real.rpow_mul bp.le,Real.rpow_ofNat]
    _ ≤ (Height.mulHeight Y)^(1-ξ) := Real.rpow_le_rpow (pow_nonneg bp.le _) pair (by norm_num [ξ])
    _ ≤ _ := bound
  calc
    _ ≤ V⁻¹*(V*coeffHeight (affineCubicClosure f (l:K) a)) := mul_le_mul_of_nonneg_left le (inv_nonneg.mpr vp.le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ vp.ne',one_mul]

/-- The entire M ≥ B branch, including singleton generators at arbitrary
vertex height, follows from the auxiliary cover and BCK over each fixed number field. -/
theorem affineRuledCubic_largeWeight_of_curves (aux : Claim.surfaceAndConicCovers) (curvesIn : CurveCountingInput)
    (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (g : Poly (𝓞 K) 3) (B : ℝ), 2 ≤ B → g.totalDegree = 3 →
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) g
      smoothTop f → B ≤ weightedCoefficientHeight g B → CardBound (zeroBox f B) (C*B^(1+ε)) := by
  let η := ε/3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨M,hM,s,hs,model⟩ := weightedAffine_dilation K
  obtain ⟨D,hD,cut⟩ := auxiliaryDegree_of_height K aux M s η hM hs hη
  obtain ⟨C,hC,count⟩ := smoothAffine_count_of_cut_and_curves curvesIn K D η hD hη
  refine ⟨C,hC,?_⟩
  intro g B hB deg f smooth high
  have degree : f.totalDegree = 3 := by
    simpa only [f,totalDegree,support_map_of_injective g RingOfIntegers.coe_injective] using deg
  obtain ⟨l,nl,a,height,points⟩ := model g B hB deg smooth high
  have geo := affineCubicClosure_geo degree smooth l nl a
  obtain ⟨m,P,hm,hom,proper,van⟩ := cut _ B geo hB height
  have vanishes (x) (hx : x ∈ zeroBox f B) : eval (dilationVector a x l) P = 0 := by
    apply (dilationPoint_mem_iff nl hom).mp (van ⟨(dilationPoint_mem_iff nl geo.1).mpr ?_,points x hx.1⟩)
    exact (affineCubicClosure_point f degree l a x).trans (by rw [hx.2,mul_zero])
  obtain ⟨H,homH,pr,hit⟩ := affineCut_pullback nl hom proper vanishes
  simpa only [show 3*η = ε by dsimp [η]; ring] using count f B hB degree smooth m H hm homH pr hit

theorem affineRuledCubic_largeWeight (aux : Claim.surfaceAndConicCovers) (bck : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (g : Poly (𝓞 K) 3) (B : ℝ), 2 ≤ B → g.totalDegree = 3 →
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) g
      smoothTop f → B ≤ weightedCoefficientHeight g B → CardBound (zeroBox f B) (C*B^(1+ε)) :=
  affineRuledCubic_largeWeight_of_curves aux (curveCountingInput_of_published bck) K ε hε

end DimensionGrowth
