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

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.StrongCoefficientReduction
public import DimensionGrowth.Sharp.StrictRuled
public import DimensionGrowth.Sharp.StrictSlice
import Mathlib.Tactic

/-! Exact endpoint. Adapted from StrongCoefficientReduction. -/
@[expose] public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpCut

theorem regularSlice (curvesIn : CurveCountingInput) (primes : Claim.primeIdealEstimates)
    (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain) (K : Type) [Field K] [NumberField K]
    (low : ordinaryLowCurveEstimate K) {A c : ℝ} (hA : 1 ≤ A) (hc : 0 < c) :
    ∃ H > (0:ℝ), ∀ B ≥ (2:ℝ), ∀ f : Poly (𝓞 K) 3,
      let g := MvPolynomial.map (algebraMap (𝓞 K) K) f
      f.totalDegree = 3 → smoothTop g → ¬ruled (geometric (affineCubicClosure g 1 0)) →
      largeCoefficients g (B^A) → c*B^((19/25:ℝ)*(1-1/10000)) ≤ weightedCoefficientHeight f B →
      CardBound (zeroBox g B) (H*B) := by
  let θ : ℝ := 1/1000000
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨ζ,J,hz,zθ,loss,hJ,estimate⟩ := low A c θ hA hc hθ
  obtain ⟨V,W,hV,hW,reduce⟩ := primeCost curvesIn primes other gain K hA hc hθ hz loss le_rfl zθ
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
    have second := Real.rpow_le_rpow_of_exponent_le one
      (show (10/11-1/100000+θ)+(1/11+θ) ≤ 1 by norm_num [θ])
    rw [Real.rpow_one] at second
    apply bound.weaken
    calc
      _ = V*B+(W*J)*B^((10/11-1/100000+θ)+(1/11+θ)) := by
        rw [Real.rpow_add bp (10/11-1/100000+θ)]; ring
      _ ≤ (V+W*J)*B := by rw [add_mul];gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) bp.le
  · have sub : zeroBox g B ⊆ box := fun x hx ↦
      ⟨⟨hx.1.1,fun i v ↦ (hx.1.2 i v).trans ((le_of_not_ge large).trans (le_max_right ..))⟩,map_zero _⟩
    exact ⟨finite.subset sub,(Nat.cast_le.mpr (Set.ncard_le_ncard sub finite)).trans
      ((le_add_of_nonneg_left vpos.le).trans (le_mul_of_one_le_right (by positivity)
        one))⟩

/-- Return to the smooth-top affine chart over K. Reconstruction uses
the actual box, and scalar normalization preserves the height of its top. -/
theorem affineSlice (curvesIn : CurveCountingInput) (primes : Claim.primeIdealEstimates)
    (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (aux : Claim.surfaceAndConicCovers) (geom : Claim.ruledSurfaceGeometry)
    (K : Type) [Field K] [NumberField K] (low : ordinaryLowCurveEstimate K)
    (c : ℝ) (hc : 0 < c) :
    ∃ H > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      c*B^((19/25:ℝ)*(1-1/10000)) ≤ coeffHeight (homogeneousComponent 3 f) →
      CardBound (zeroBox f B) (H*B) := by
  obtain ⟨A,M,hA,hM,models⟩ := affineTernaryCubic_boxModel K
  obtain ⟨H,hH,nonruled⟩ := regularSlice curvesIn primes other gain K low hA hc
  obtain ⟨R,hR,ruledBound⟩ := cone aux curvesIn K hA
  refine ⟨M+H+R,by positivity,?_⟩
  intro f B big deg sm high
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have scale := bp.le
  have top := smoothTernaryTop_geo deg sm
  rcases models f B big deg top with small | ⟨s,p,ns,model,coeff⟩
  · apply small.weaken
    exact mul_le_mul_of_nonneg_right (by linarith) bp.le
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
    obtain ⟨v,hv,_⟩ := smoothAffineCone_vertex dg smooth rank
    have size : largeCoefficients g (B^A) := eq.symm ▸ coeff
    exact (ruledBound p v B big dp smooth size (affineCone_translatedEquation dg hv)).weaken
      (mul_le_mul_of_nonneg_right (by linarith) scale)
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

end DimensionGrowth.SharpCut
