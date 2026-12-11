/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.StrongSliceReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCutoffSlices
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedConicCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedPlaneCubicCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedSpaceCubicCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeSingletons
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceGeometry
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DegreeDropHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ProjectiveCubicCoefficients
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Local estimates and their assembly for the full projective the strong coefficient-height cutoff.
The height loss in the ternary restriction, the reconstruction of an
integral model, ruled slices and the bounded-height interval are included. -/

@[expose] public noncomputable section
open Filter NumberField MvPolynomial
namespace DimensionGrowth

/-- The ordinary component estimates used in the strong coefficient-height cutoff. The loss
θ may be arbitrarily small. The sieve width and all constants precede
the cubic, prime, residue and auxiliary component. -/
def ordinaryComponentEstimateOn (K : Type) [Field K] [NumberField K]
    (family : Ideal (Poly K 4) → ℕ → Prop) : Prop :=
  ∀ (A c θ : ℝ), 1 ≤ A → 0 < c → 0 < θ →
    ∃ ζ J : ℝ, 0 < ζ ∧ ζ ≤ θ ∧ 2*ζ ≤ 3/44 ∧ 0 < J ∧ ∀ᶠ B : ℝ in atTop,
    ∀ f : Poly (𝓞 K) 3, let g := MvPolynomial.map (algebraMap (𝓞 K) K) f
    f.totalDegree = 3 → smoothTop g → ¬ruled (geometric (affineCubicClosure g 1 0)) →
    largeCoefficients g (B^A) → c*B^((19/25:ℝ)*(1-1/10000)) ≤ weightedCoefficientHeight f B →
    ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red →
      (Fintype.card k).Prime → B^(9/22:ℝ) ≤ Fintype.card k → (Fintype.card k:ℝ) ≤ 2*B^(9/22:ℝ) →
      let h := MvPolynomial.map red f
      h.totalDegree = 3 → smoothTop h → Irreducible (geometric h) → ∀ r : Vec k 3,
      (retainedClassPoints red f B (B^(3/22-ζ)) r).Nonempty → ordinaryCubicResidue h r →
      ordinaryComponentBoundOn family red f B (B^(3/22-ζ)) r (J*B^(1/11+θ))

abbrev ordinaryComponentEstimate (K : Type) [Field K] [NumberField K] (degrees : ℕ → Prop) :=
  ordinaryComponentEstimateOn K (fun _ ↦ degrees)

/-- Cubic components with no projective plane equation over the ground field. -/
abbrev ordinarySpaceCubicEstimate (K : Type) [Field K] [NumberField K] :=
  ordinaryComponentEstimateOn K (fun I e ↦ e = 3 ∧ ¬ ∃ w : Vec K 4, w ≠ 0 ∧ linForm w ∈ I)

abbrev ordinaryLowCurveEstimate (K : Type) [Field K] [NumberField K] :=
  ordinaryComponentEstimate K (fun e ↦ e = 2 ∨ e = 3)

/-- The original box estimate for conics supplies the degree-two branch
uniformly for the very same sieve width selected in the cubic estimate. -/
theorem ordinaryLowCurveEstimate_of_cubics (other : Claim.otherPrimesGain)
    (K : Type) [Field K] [NumberField K] (cubics : ordinaryComponentEstimate K (· = 3)) : ordinaryLowCurveEstimate K := by
  intro A c θ hA hc hθ
  obtain ⟨ζ,J,hz,zθ,loss,hJ,cubic⟩ := cubics A c θ hA hc hθ
  refine ⟨ζ,max 20 J,hz,zθ,loss,hJ.trans_le (le_max_right ..),?_⟩
  filter_upwards [cubic,retainedOriginalConic_count other K θ hθ,eventually_ge_atTop (1:ℝ)] with B three two one
  intro f g deg sm nr coeff weight k _ _ red sur hp lo hi h dh sh ir r ne ord I e which pr geo dim inside
  have card : (RingHom.ker red).absNorm = Fintype.card k := (RingHom.ker red).absNorm_eq_natCard.trans
    ((Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv).trans Nat.card_eq_fintype_card)
  have nonneg := Real.rpow_nonneg (zero_le_one.trans one) (1/11+θ)
  rcases which with rfl | rfl
  · exact (two k red sur (card ▸ lo) (card ▸ hi) f r _ dh ord I pr geo dim inside).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) nonneg)
  · exact (three f deg sm nr coeff weight k red sur hp lo hi dh sh ir r ne ord I 3 rfl pr geo dim inside).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) nonneg)

/-- Use the same sieve width in both cubic cases. A planar component has
cost O(B^(1/12+ζ/3+θ/2)), uniformly in the plane and the chosen prime. -/
theorem ordinaryLowCurveEstimate_of_spaceCubics (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] (space : ordinarySpaceCubicEstimate K) : ordinaryLowCurveEstimate K := by
  apply ordinaryLowCurveEstimate_of_cubics other K
  intro A c θ hA hc hθ
  obtain ⟨ζ,J,hz,zθ,loss,hJ,nonplanar⟩ := space A c θ hA hc hθ
  obtain ⟨C,hC,planar⟩ := retainedOriginalPlaneCubic_count other gain K (η := θ/2) (by positivity) hz.le loss
  refine ⟨ζ,max C J,hz,zθ,loss,hJ.trans_le (le_max_right ..),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),nonplanar,planar] with B one spaceCount planeCount
  intro f g deg sm nr coeff weight k _ _ red sur hp lo hi h dh sh ir r ne ord I e degree pr geo dim inside
  subst e
  have nonneg := Real.rpow_nonneg (zero_le_one.trans one) (1/11+θ)
  by_cases plane : ∃ w : Vec K 4, w ≠ 0 ∧ linForm w ∈ I
  · have card : (RingHom.ker red).absNorm = Fintype.card k := (RingHom.ker red).absNorm_eq_natCard.trans
      ((Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv).trans Nat.card_eq_fintype_card)
    have count := planeCount k red sur hp (card ▸ lo) (card ▸ hi) f r deg.le ord I pr geo dim plane
    exact count.weaken (mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow_of_exponent_le one (by linarith : 1/12+ζ/3+θ/2 ≤ 1/11+θ))
      (Real.rpow_nonneg (zero_le_one.trans one) _) ((zero_le_one.trans hC).trans (le_max_left ..)))
  · exact (spaceCount f deg sm nr coeff weight k red sur hp lo hi dh sh ir r ne ord I 3 ⟨rfl,plane⟩ pr geo dim inside).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) nonneg)

/-- The ordinary conic and cubic estimates meet the same cutoff in every
fixed number field. The nonplanar case uses the actual projected equation. -/
theorem ordinaryLowCurveEstimate_proved (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] : ordinaryLowCurveEstimate K := by
  apply ordinaryLowCurveEstimate_of_spaceCubics other gain K
  intro A c θ _ _ hθ
  let ζ := min θ (3/88)
  have hz : 0 < ζ := lt_min hθ (by norm_num)
  have zθ : ζ ≤ θ := min_le_left ..
  have loss : 2*ζ ≤ 3/44 := by linarith [show ζ ≤ 3/88 from min_le_right ..]
  obtain ⟨C,hC,count⟩ := retainedNonplanarCubic_count other gain K (η := θ/2) (by positivity) hz.le loss
  refine ⟨ζ,C,hz,zθ,loss,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),count] with B one bound
  intro f g deg _ _ _ _ k _ _ red sur hp lo hi h _ _ _ r _ ord I e family pr geo dim inside
  obtain ⟨rfl,space⟩ := family
  have norm : (RingHom.ker red).absNorm = Fintype.card k := (RingHom.ker red).absNorm_eq_natCard.trans
    ((Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv).trans Nat.card_eq_fintype_card)
  exact (bound k red sur hp (norm ▸ lo) (norm ▸ hi) f r deg ord I pr geo dim space inside).weaken
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (zero_le_one.trans hC))

/-- The reduction retaining the original secant-parametrization input. -/
theorem ordinaryLowCurveEstimate_of_twoBoundaryCubics (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] (_multi : twoBoundarySpaceCubicCount K) : ordinaryLowCurveEstimate K :=
  ordinaryLowCurveEstimate_proved other gain K

/-- Once the local estimate is supplied, the nonruled slice bound holds
at every relative height at least two, uniformly in the integral equation. -/
theorem CurveCountingInput.nonruledStrongSlice_of_lowCurves (curvesIn : CurveCountingInput) (primes : Claim.primeIdealEstimates)
    (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain) (K : Type) [Field K] [NumberField K]
    (low : ordinaryLowCurveEstimate K) {A c ε : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ H > (0:ℝ), ∀ B ≥ (2:ℝ), ∀ f : Poly (𝓞 K) 3,
      let g := MvPolynomial.map (algebraMap (𝓞 K) K) f
      f.totalDegree = 3 → smoothTop g → ¬ruled (geometric (affineCubicClosure g 1 0)) →
      largeCoefficients g (B^A) → c*B^((19/25:ℝ)*(1-1/10000)) ≤ weightedCoefficientHeight f B →
      CardBound (zeroBox g B) (H*B^(1+ε)) := by
  let θ := ε/4
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨ζ,J,hz,zθ,loss,hJ,estimate⟩ := low A c θ hA hc hθ
  obtain ⟨V,W,hV,hW,reduce⟩ := curvesIn.strongSlice_of_ordinaryLowCurves primes other gain K hA hc hθ hz loss
  obtain ⟨B₀,eventual⟩ := eventually_atTop.mp (reduce.and estimate)
  let T := max 2 B₀
  let box := zeroBox (0 : Poly K 3) T
  have finite : box.Finite := zeroBox_finite 0 T ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..))
  let H := (V+W*J)+(box.ncard:ℝ)
  have vpos : 0 < V+W*J := by positivity
  refine ⟨H,by dsimp only [H]; positivity,?_⟩
  intro B big f g deg sm nr coeff weight
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  by_cases large : B₀ ≤ B
  · obtain ⟨slice,perCurve⟩ := eventual B large
    have bound := slice f deg sm nr coeff weight (J*B^(1/11+θ)) (by positivity)
      (perCurve f deg sm nr coeff weight)
    have first := Real.rpow_le_rpow_of_exponent_le one (show 1+ζ+3*θ ≤ 1+ε by dsimp [θ] at *; linarith)
    have second := Real.rpow_le_rpow_of_exponent_le one
      (show (10/11+θ)+(1/11+θ) ≤ 1+ε by dsimp [θ]; linarith)
    apply bound.weaken
    calc
      _ = V*B^(1+ζ+3*θ)+(W*J)*B^((10/11+θ)+(1/11+θ)) := by rw [Real.rpow_add bp (10/11+θ)]; ring
      _ ≤ (V+W*J)*B^(1+ε) := by
        rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left first hV.le) (mul_le_mul_of_nonneg_left second (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)
  · have sub : zeroBox g B ⊆ box := fun x hx ↦
      ⟨⟨hx.1.1,fun i v ↦ (hx.1.2 i v).trans ((le_of_not_ge large).trans (le_max_right ..))⟩,map_zero _⟩
    exact ⟨finite.subset sub,(Nat.cast_le.mpr (Set.ncard_le_ncard sub finite)).trans
      ((le_add_of_nonneg_left vpos.le).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow one (by linarith))))⟩

/-- Return to the smooth-top affine chart over K. Reconstruction uses
the actual box, and scalar normalization preserves the height of its top. -/
theorem CurveCountingInput.strongAffineSlice_of_lowCurves (curvesIn : CurveCountingInput) (primes : Claim.primeIdealEstimates)
    (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (ruledCase : Claim.affineRuledCubic) (geom : Claim.ruledSurfaceGeometry)
    (K : Type) [Field K] [NumberField K] (low : ordinaryLowCurveEstimate K)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ H > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      c*B^((19/25:ℝ)*(1-1/10000)) ≤ coeffHeight (homogeneousComponent 3 f) →
      CardBound (zeroBox f B) (H*B^(1+ε)) := by
  obtain ⟨A,M,hA,hM,models⟩ := affineTernaryCubic_boxModel K
  obtain ⟨H,hH,nonruled⟩ := curvesIn.nonruledStrongSlice_of_lowCurves primes other gain K low hA hc hε
  obtain ⟨R,hR,ruledBound⟩ := ruledCase K ε hε
  refine ⟨M+H+R,by positivity,?_⟩
  intro f B big deg sm high
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have scale := Real.rpow_nonneg bp.le (1+ε)
  have top := smoothTernaryTop_geo deg sm
  rcases models f B big deg top with small | ⟨s,p,ns,model,coeff⟩
  · apply small.weaken
    have le : B ≤ B^(1+ε) := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le one (by linarith))
    exact mul_le_mul (by linarith) le bp.le (by positivity)
  let ι := algebraMap (𝓞 K) K
  let g := MvPolynomial.map ι p
  have eq : g = s • f := model
  have dg : g.totalDegree = 3 := by rw [eq]; simpa only [totalDegree,support_smul_eq ns] using deg
  have dp : p.totalDegree = 3 := by simpa only [g,ι,totalDegree,support_map_of_injective p RingOfIntegers.coe_injective] using dg
  have smooth : smoothTop g := by
    change singularCone (geometric (homogeneousComponent g.totalDegree g)) ⊆ {0}
    rw [dg,eq]
    simpa [smoothTop,atInfinity,deg,geometric,smul_eq_C_mul,singularCone,ns] using sm
  have same : zeroBox g B = zeroBox f B := by ext x; simp [zeroBox,eq,smul_eq_C_mul,ns]
  rw [← same]
  by_cases ruledG : ruled (geometric (affineCubicClosure g 1 0))
  · have form := affineCubicClosure_geo dg smooth 1 one_ne_zero 0
    have rank := geom (Alg K) _ (form.1.map _) form.2 (affineCubicClosure_singularDimension dg smooth) ruledG
    rw [effective_baseChange,← affineCubicClosure_effective] at rank
    exact (ruledBound g dg (smoothTernaryTop_geo dg smooth) (Or.inl rank) B big).weaken (mul_le_mul_of_nonneg_right (by linarith) scale)
  · have height : coeffHeight (homogeneousComponent 3 f) ≤ weightedCoefficientHeight p B := by
      have scalar : coeffHeight (s • homogeneousComponent 3 f) = coeffHeight (homogeneousComponent 3 f) :=
        Finsupp.mulHeight_smul _ ns
      have upper := leadingPart_le_weightedHeight p (fun zero ↦ by simp [zero] at dp) B
      rw [dp,boundary_map_homogeneousComponent] at upper
      change coeffHeight (homogeneousComponent 3 g) ≤ _ at upper
      rwa [eq,map_smul,scalar] at upper
    have size : largeCoefficients g (B^A) := eq.symm ▸ coeff
    exact (nonruled B big p dp smooth ruledG size (high.trans height)).weaken
      (mul_le_mul_of_nonneg_right (by linarith) scale)

/-- The local low-degree bounds and listed arithmetic and geometric premises give the strong
projective coefficient-height cutoff. -/
theorem CurveCountingInput.strongCoefficientCutoff_of_lowCurves (curvesIn : CurveCountingInput)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase)
    (ruledCase : Claim.affineRuledCubic) (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (primes : Claim.primeIdealEstimates) (restriction : Claim.retainedTernaryRestriction)
    (geom : Claim.ruledSurfaceGeometry)
    (low : ∀ (K : Type) [Field K] [NumberField K], ordinaryLowCurveEstimate K) :
    Claim.strongCoefficientCutoff := by
  intro K _ _ n ε hε
  obtain ⟨D,hD,normal⟩ := normalCutoff_of_affineSlices restriction K n
    (by norm_num : 0 < (19/25:ℝ)*(1-1/10000)) (by norm_num : (19/25:ℝ)*(1-1/10000) < 19/25)
    (curvesIn.strongAffineSlice_of_lowCurves primes other gain ruledCase geom K (low K)) ε hε
  obtain ⟨C,hC,otherCase⟩ := nonnormal K n ε hε
  refine ⟨C+D,by positivity,fun F geo B big fam ↦ ?_⟩
  have scale := Real.rpow_nonneg (by linarith : 0 ≤ B) ((n:ℝ)-2+ε)
  by_cases sg : singularCodim F 1
  · exact (otherCase F geo B big ⟨by have := fam.1; omega,Or.inl sg⟩).weaken
      (mul_le_mul_of_nonneg_right (by linarith) scale)
  · exact (normal F geo B big ⟨fam.1,sg,fam.2⟩).weaken (mul_le_mul_of_nonneg_right (by linarith) scale)

abbrev nonruledStrongSlice_of_lowCurves (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).nonruledStrongSlice_of_lowCurves

abbrev strongAffineSlice_of_lowCurves (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).strongAffineSlice_of_lowCurves

theorem strongCoefficientCutoff_of_lowCurves (nonnormal : Claim.nonnormalOrPlaneCubicBase)
    (ruledCase : Claim.affineRuledCubic) (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (primes : Claim.primeIdealEstimates) (restriction : Claim.retainedTernaryRestriction)
    (geom : Claim.ruledSurfaceGeometry) (pub : Claim.publishedCounting)
    (low : ∀ (K : Type) [Field K] [NumberField K], ordinaryLowCurveEstimate K) :
    Claim.strongCoefficientCutoff :=
  (curveCountingInput_of_published pub).strongCoefficientCutoff_of_lowCurves
    nonnormal ruledCase other gain primes restriction geom low

end DimensionGrowth
