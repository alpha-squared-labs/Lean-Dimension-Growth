/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.TranslatedConeHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.FramedTernaryEquation

/-! The small-weight branch of the ruled affine cubic estimate over an arbitrary number field.
The same frame gives integral coordinates for all original directions and
an integral ternary cubic of polynomial coefficient width. -/

public noncomputable section
open NumberField Module MvPolynomial
namespace DimensionGrowth

theorem smallWeightCone_frame (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 ≤ A) :
    smallWeightDirectionFrame K A := by
  classical
  obtain ⟨a,ha,minima⟩ := translatedCone_minimumFrame K
  obtain ⟨b,hb,height⟩ := translatedCone_coefficientHeight K
  let C₀ := a*b
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le ha hb
  obtain ⟨E,hE,equation⟩ := translatedFrame_integralEquation K A C₀ hA hC₀
  refine ⟨E,C₀,hE,zero_lt_one.trans_le hC₀,?_⟩
  intro g v B f hB deg top size translated small _ _
  let G := homogeneousComponent 3 f
  have degree : f.totalDegree = 3 := by
    simpa only [f,totalDegree,support_map_of_injective g RingOfIntegers.coe_injective] using deg
  have smooth : singularCone (geometric G) ⊆ {0} := by simpa only [G,smoothTop,atInfinity,degree] using top
  have hom : G.IsHomogeneous 3 := homogeneousComponent_mem 3 f
  have nz : G ≠ 0 := (smoothTernaryTop_geo degree top).irreducible.ne_zero
  have coeff : largeCoefficients G (B^A) := by
    intro m hm
    have original : m ∈ f.support ∧ m.degree = 3 := by
      simpa only [G,support_homogeneousComponent,Finset.mem_filter] using hm
    simpa [G,coeff_homogeneousComponent,original.2] using size m original.1
  have unit : 1 ≤ B := by linarith
  let R := B^((finrank ℚ K:ℝ)⁻¹)
  let l := ⌈R⌉₊
  have hR : 1 ≤ R := Real.one_le_rpow unit (by positivity)
  have scale : (l:ℝ) ≤ 2*R := (Nat.ceil_lt_add_one (zero_le_one.trans hR)).le.trans (by linarith)
  obtain ⟨T,W,ones,coords,bound⟩ := minima l v B unit (Nat.le_ceil R)
  have volume : ∏ i, W i ≤ C₀*B^4 := calc
    _ ≤ a*coeffHeight (linearPullback (translatedConeInput (l:K) v) G) := bound G hom smooth
    _ ≤ a*(b*B^3*weightedCoefficientHeight g B) :=
      mul_le_mul_of_nonneg_left (height g G v l B deg hom nz unit scale translated) (zero_le_one.trans ha)
    _ ≤ a*(b*B^3*B) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left small.le (mul_nonneg (zero_le_one.trans hb) (pow_nonneg (zero_le_one.trans unit) _)))
      (zero_le_one.trans ha)
    _ = C₀*B^4 := by dsimp only [C₀]; ring
  obtain ⟨F,s,ns,eq,fit⟩ := equation T v W G B hB hom coeff ones volume coords
  refine ⟨T.symm,F,s,W,ns,eq,fit,fun i ↦ zero_lt_one.trans_le (ones i),volume,?_⟩
  intro x hx
  have sizes := coords x hx.1.1
  let z (i : Fin 3) : 𝓞 K := ⟨T (x-v) i,(sizes i).1⟩
  exact ⟨z,1,one_ne_zero,by rw [one_smul]; rfl,sizes⟩

/-- The direct proof of the ruled affine cubic estimate uses the auxiliary cover, the two
curve estimates and simultaneous good reduction. -/
theorem affineRuledCubic_of_curves (aux : Claim.surfaceAndConicCovers) (curvesIn : CurveCountingInput)
    (good : Claim.goodReduction) : Claim.affineRuledCubic :=
  affineRuledCubic_of_singletons_and_curves aux curvesIn fun K _ _ A _ hA hε ↦
    smallWeightSingletons_of_frame good K hε (smallWeightCone_frame K A hA)

theorem affineRuledCubic_of_counting (aux : Claim.surfaceAndConicCovers) (pub : Claim.publishedCounting)
    (good : Claim.goodReduction) : Claim.affineRuledCubic :=
  affineRuledCubic_of_curves aux (curveCountingInput_of_published pub) good

end DimensionGrowth
