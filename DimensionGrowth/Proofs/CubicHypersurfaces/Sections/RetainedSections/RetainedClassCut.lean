/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedClassSum
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.SpecifiedJetCovers
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeSingletons

/-! Construct the auxiliary cut on the actual integral points of each
retained class at the coefficient threshold of the strong coefficient-height cutoff. -/

public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The retained lower bound on the coefficient height and the prime scale give a covering degree
`O(B^(1/11))`. -/
theorem retainedCover_heightScale {B M P c : ℝ} (one : 1 ≤ B) (hc : 0 < c)
    (height : c*B^((19/25:ℝ)*(1-1/10000)) ≤ M) (prime : B^(9/22:ℝ) ≤ P) :
    max 1 (B^(1/Real.sqrt 3)*M^(-1/(6*Real.sqrt 3))*P^(-7/(4*Real.sqrt 3))) ≤
      max 1 (c^(-1/(6*Real.sqrt 3))) * B^(1/11:ℝ) := by
  let s := Real.sqrt 3
  let μ := (19/25:ℝ)*(1-1/10000)
  have sp : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have square : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have sl : (433/250:ℝ) ≤ s := by nlinarith
  have bp := zero_lt_one.trans_le one
  have exp : 1/s + μ*(-1/(6*s)) + (9/22)*(-7/(4*s)) ≤ 1/11 := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 132*s)).mp
    dsimp only [μ]; field_simp [sp.ne']; nlinarith
  have mb := Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.rpow_pos_of_pos bp μ)) height
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ) ≤ 0) (by positivity : 0 ≤ 6*s))
  have pb := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos bp (9/22)) prime
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-7:ℝ) ≤ 0) (by positivity : 0 ≤ 4*s))
  let W := max 1 (c^(-1/(6*s)))
  have posM : 0 < M := (mul_pos hc (Real.rpow_pos_of_pos bp _)).trans_le height
  have posP : 0 < P := (Real.rpow_pos_of_pos bp _).trans_le prime
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) (Real.one_le_rpow one (by norm_num))) ?_
  calc
    _ ≤ B^(1/s)*((c*B^μ)^(-1/(6*s)))*(B^(9/22:ℝ))^(-7/(4*s)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left mb (Real.rpow_nonneg bp.le _)) pb
        (Real.rpow_nonneg posP.le _) (by positivity)
    _ = c^(-1/(6*s))*B^(1/s+μ*(-1/(6*s))+(9/22)*(-7/(4*s))) := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le,← Real.rpow_mul bp.le,
        Real.rpow_add bp (1/s+_),Real.rpow_add bp (1/s)]; ring
    _ ≤ W*B^(1/11:ℝ) := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le one exp)
      (Real.rpow_nonneg bp.le _) ((zero_le_one' ℝ).trans (le_max_left ..))

/-- One proper affine equation covers the whole retained fibre. Its
degree constant is chosen before the cubic, the prime and the class. -/
theorem retainedSurface_classCut (bounds : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] {A c η : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hη : 0 < η) :
    ∃ D > (0:ℝ), ∀ᶠ B : ℝ in atTop, ∀ f : Poly (𝓞 K) 3,
      let g := map (algebraMap (𝓞 K) K) f
      f.totalDegree = 3 → smoothTop g → largeCoefficients g (B^A) →
      c*B^((19/25:ℝ)*(1-1/10000)) ≤ weightedCoefficientHeight f B →
      ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red →
      5 < ringChar k → (map red f).totalDegree = 3 → Irreducible (geometric (map red f)) →
      let P := ((RingHom.ker red).absNorm:ℝ)
      B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (r : Vec k 3) (Y : ℝ),
      (retainedClassPoints red f B Y r).Nonempty →
      ∃ G : Poly K 3, ¬ geometric g ∣ geometric G ∧
        (∀ x ∈ retainedClassPoints red f B Y r, eval (fun i ↦ (x i:K)) G = 0) ∧
        (G.totalDegree:ℝ) ≤ D*B^(1/11+η:ℝ) := by
  let E := A+1
  have aE : A ≤ E := by dsimp [E]; linarith
  let W := max 1 (c^(-1/(6*Real.sqrt 3)))
  have wp : 0 < W := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨5*W,by positivity,?_⟩
  filter_upwards [specifiedSurfaceJet_cover bounds gain K E η (hA.trans aE) hη,eventually_ge_atTop (2:ℝ)] with B cut big
  intro f g degree smooth size high k _ _ red sur ch dRed ir P lo hi r Y nonempty
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have bA : B ≤ B^A := by simpa using Real.rpow_le_rpow_of_exponent_le one hA
  have raise := Real.rpow_le_rpow_of_exponent_le one aE
  have cap : P ≤ B^E := calc
    _ ≤ 2*B^(9/22:ℝ) := hi
    _ ≤ B^A*B := mul_le_mul (big.trans bA)
      (by simpa using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (9/22:ℝ) ≤ 1))
      (Real.rpow_nonneg bp.le _) (Real.rpow_nonneg bp.le _)
    _ = _ := by rw [show E = A+1 from rfl,Real.rpow_add bp,Real.rpow_one]
  let S := retainedClassPoints red f B Y r
  have finite : S.Finite := (tangentDirections_card K one).1.subset (fun _ h ↦ h.1.1.2)
  let := finite.fintype
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨j,hj⟩ := ha.1.2.1
  have unit : eval r (pderiv j (map red f)) ≠ 0 := by
    rw [← ha.2,pderiv_map,← MvPolynomial.map_eval]
    exact hj
  have dg : g.totalDegree = 3 := by simpa only [g,totalDegree,support_map_of_injective f RingOfIntegers.coe_injective] using degree
  obtain ⟨G,proper,van,order⟩ := cut f B one (bA.trans raise) degree
    (cubicAffine_geometric dg (smoothTernaryTop_geo dg smooth))
    (fun j hj ↦ ⟨(size j hj).1,fun v ↦ ((size j hj).2 v).trans raise⟩)
    k red sur ch dRed ir cap (fun x : S ↦ x.val)
    (fun x ↦ ⟨x.property.1.1.1,fun i ↦ (x.property.1.1.2 i).1,fun i ↦ (x.property.1.1.2 i).2⟩)
    ⟨r,fun x j ↦ congrFun x.property.2 j,j,unit⟩
  refine ⟨G,proper,fun x hx ↦ van ⟨x,hx⟩,order.trans ?_⟩
  have height := retainedCover_heightScale one hc high lo
  calc
    _ ≤ 5*B^η*(W*B^(1/11:ℝ)) := mul_le_mul_of_nonneg_left height (by positivity)
    _ = _ := by rw [Real.rpow_add bp]; ring

end DimensionGrowth
