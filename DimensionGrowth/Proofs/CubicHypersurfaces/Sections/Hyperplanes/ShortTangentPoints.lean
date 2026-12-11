/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.ResidueCurveBudget
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.TangentPrimeSelection
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCoefficientCutoff
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffinePolynomialTests
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The true short tangents discarded before prime selection in the strong coefficient-height cutoff.
Each nonzero direction gives a proper quadratic polar of the same
projective closure. All counts take place in the original integral box. -/

public noncomputable section
open MvPolynomial NumberField Module
open scoped BigOperators Classical
namespace DimensionGrowth

/-- Identify the gradient pairing for the affine equation with evaluation
of the projective polar in the direction at infinity. -/
theorem affineCubicClosure_polarValue {k : Type} [Field k] [Infinite k] {f : Poly k 3}
    (deg : f.totalDegree = 3) (x y : Vec k 3) :
    eval (Fin.snoc x 1) (polar (affineCubicClosure f 1 0) (Fin.snoc y 0)) = jetLinear f x y := by
  let F := affineCubicClosure f 1 0
  let φ : Poly k 4 →ₐ[k] Poly k 3 := aeval (Fin.snoc X (C (1:k)))
  have value (G : Poly k 4) (z : Vec k 3) : eval z (φ G) = eval (Fin.snoc z 1) G := by
    induction G using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add g h hg hh => simp only [map_add,hg,hh]
    | mul_X g i hg =>
      simp only [map_mul,hg,eval_X]
      congr 1
      cases i using Fin.lastCases <;> simp only [φ,aeval_X,Fin.snoc_last,Fin.snoc_castSucc,eval_C,eval_X]
  have chart : φ F = f := by
    apply MvPolynomial.funext
    intro z
    rw [value]
    simpa [F] using affineCubicClosure_chartValue f deg 1 0 z
  have deriv (j : Fin 3) : eval (Fin.snoc x 1) (pderiv j.castSucc F) = eval x (pderiv j f) := by
    have h : pderiv j (φ F) = φ (pderiv j.castSucc F) := by
      dsimp only [φ]
      rw [pderiv_aeval,Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last,pderiv_C,mul_zero,add_zero]
      simp [pderiv_X,Pi.single_apply]
    rw [← value,← h,chart]
  change eval _ (polar F _) = _
  simp only [polar,smul_eq_C_mul,map_sum,map_mul,eval_C,jetLinear]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,zero_mul,add_zero,deriv,mul_comm]

/-- A nonzero affine direction cuts a smooth-top cubic properly. -/
theorem affineTangentPolar_proper {k : Type} [Field k] [CharZero k] {f : Poly k 3}
    (deg : f.totalDegree = 3) (smooth : smoothTop f) {y : Vec k 3} (ny : y ≠ 0) :
    ¬ affineCubicClosure f 1 0 ∣ polar (affineCubicClosure f 1 0) (Fin.snoc y 0) := by
  let F := affineCubicClosure f 1 0
  let w := Fin.snoc (α := fun _ ↦ k) y 0
  have nw : polar F w ≠ 0 := by
    intro zero
    have h := affineCubicClosure_vertexAtInfinity deg smooth w zero (Fin.snoc_last ..)
    exact ny (funext fun i ↦ by simpa [w] using congrFun h i.castSucc)
  have geo := affineCubicClosure_geo deg smooth 1 one_ne_zero 0
  intro dvd
  have le := totalDegree_le_of_dvd_of_isDomain dvd nw
  rw [geo.1.totalDegree geo.irreducible.ne_zero,(cubicPolar_homogeneous geo.1 w).totalDegree nw] at le
  omega

/-- Uniform in the original cubic and the direction. The repeated lines
are counted once for all directions by `affineSurface_repeatedLines`. -/
theorem CurveCountingInput.trueTangentDirection_count (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    (η : ℝ) (hη : 0 < η) : ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ), ∀ (f : Poly K 3),
      f.totalDegree = 3 → smoothTop f → ∀ y : Vec K 3, y ≠ 0 →
      CardBound {x ∈ zeroBox f B | x ∉ repeatedAffineLinePoints (affineCubicClosure f 1 0) B ∧
        jetLinear f x y = 0} (C*B^(1/2+η:ℝ)) := by
  obtain ⟨C,κ,hC,curves⟩ := curvesIn.affineCurveFamily_degreeBudget K
  obtain ⟨L,hL,logs⟩ := logPower_height_bound κ hη
  refine ⟨18+48*C*L,by positivity,?_⟩
  intro B hB f deg smooth y ny
  let F := affineCubicClosure f 1 0
  let w := Fin.snoc (α := fun _ ↦ K) y 0
  have geo := affineCubicClosure_geo deg smooth 1 one_ne_zero 0
  obtain ⟨r,I,δ,budget,prime,pos,degree,contains,parts⟩ := cubicSection_curveFamily geo
    (cubicPolar_homogeneous geo.1 w) (affineTangentPolar_proper deg smooth ny)
  have size : ∑ i, (δ i:ℝ) ≤ 6 := by exact_mod_cast budget
  have card : (r:ℝ)*3 ≤ 18 := by
    have less : (r:ℝ) ≤ ∑ i, (δ i:ℝ) := calc
      _ = ∑ _i : Fin r, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast pos i
    linarith
  have small := (affineLinearExceptions F geo.1 B r I δ prime degree contains).weaken card
  have nonlinear := curves B hB 2 r (by decide) I δ prime degree 6 size
  have result := small.union nonlinear
  refine (result.subset ?_).weaken ?_
  · rintro x ⟨⟨box,on⟩,off,zero⟩
    have nx : Fin.snoc (α := fun _ ↦ K) x 1 ≠ 0 := fun h ↦ one_ne_zero
      (by simpa only [Fin.snoc_last,Pi.zero_apply] using congrFun h (Fin.last 3))
    have fx : eval (Fin.snoc x 1) F = 0 := by simpa [F,on] using affineCubicClosure_chartValue f deg 1 0 x
    obtain ⟨i,hi⟩ := parts _ nx fx ((affineCubicClosure_polarValue deg x y).trans zero)
    by_cases hd : 2 ≤ δ i
    · exact Or.inr ⟨box,i,hd,hi⟩
    · exact Or.inl ⟨box,off,i,by have := pos i; omega,hi⟩
  · have one : 1 ≤ B := by linarith
    have bp := zero_lt_one.trans_le one
    have sqrtBound := Real.one_le_rpow one (by norm_num : 0 ≤ (1/2:ℝ))
    have scale := Real.one_le_rpow one (by linarith : 0 ≤ 1/2+η)
    have factor : (6:ℝ)^2+2*6*B^(1/2:ℝ) ≤ 48*B^(1/2:ℝ) := by linarith
    have term := mul_le_mul (mul_le_mul_of_nonneg_left factor hC.le) (logs B hB)
      (pow_nonneg (Real.log_nonneg (by linarith)) κ) (by positivity)
    push_cast
    calc
      _ ≤ 18*B^(1/2+η:ℝ) + C*(48*B^(1/2:ℝ))*(L*B^η) :=
        add_le_add (le_mul_of_one_le_right (by norm_num) scale) term
      _ = _ := by rw [Real.rpow_add bp]; ring

/-- The integral points to be removed before testing short vectors modulo
a prime. The affine surface equation and the gradient are evaluated over
the ring of integers of the original number field. -/
@[expose] def trueShortTangentPoints {K : Type} [Field K] [NumberField K]
    (f : Poly (𝓞 K) 3) (B Y : ℝ) : Set (Vec (𝓞 K) 3) :=
  {x | eval x f = 0 ∧ (∀ i, integralWidth (x i:K) B) ∧
    ∃ y : Vec (𝓞 K) 3, y ≠ 0 ∧ (∀ i, integralWidth (y i:K) Y) ∧ jetLinear f x y = 0}

/-- The cost of all true short tangents, including the original lines
with multiple box points. The line contribution occurs only once. -/
theorem CurveCountingInput.trueShortTangent_count (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    (η : ℝ) (hη : 0 < η) : ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ), ∀ Y ≥ (1:ℝ), ∀ f : Poly (𝓞 K) 3,
      let g := map (algebraMap (𝓞 K) K) f
      g.totalDegree = 3 → smoothTop g → CardBound (trueShortTangentPoints f B Y)
        (C*(B+Y^3*B^(1/2+η:ℝ))) := by
  obtain ⟨M,hM,lines⟩ := affineSurface_repeatedLines_of_curves curvesIn.projective K
  obtain ⟨C,hC,per⟩ := curvesIn.trueTangentDirection_count K η hη
  let H := ((3:ℝ)^finrank ℚ K)^3
  refine ⟨max M (H*C),hM.trans_le (le_max_left ..),?_⟩
  intro B hB Y hY f g deg smooth
  let ι := algebraMap (𝓞 K) K
  let vec := fun x : Vec (𝓞 K) 3 ↦ ι ∘ x
  have inj : Function.Injective vec := fun _ _ eq ↦ funext fun i ↦
    RingOfIntegers.coe_injective (congrFun eq i)
  let F := affineCubicClosure g 1 0
  let U := B^(1/2+η:ℝ)
  have pos : 0 < B := by linarith
  have un : 0 ≤ U := Real.rpow_nonneg pos.le _
  let V := {y : Vec (𝓞 K) 3 | y ≠ 0 ∧ ∀ i, integralWidth (y i:K) Y}
  have dirs : CardBound V (H*Y^3) := (tangentDirections_card K hY).subset (fun _ hy ↦ hy.2)
  let S (y : V) := {x ∈ zeroBox g B | x ∉ repeatedAffineLinePoints F B ∧ jetLinear g x (vec y.val) = 0}
  have each (y : V) : CardBound (S y) (C*U) := per B hB g deg smooth _ (fun e ↦
    y.property.1 (inj (e.trans (show vec 0 = 0 by ext; simp [vec]).symm)))
  let Z := ⋃ y, S y
  have bound := cardBound_of_set_cover dirs Z S (fun _ h ↦ Set.mem_iUnion.mp h) (mul_nonneg hC.le un) each
  have all := (lines g deg smooth B hB).union bound
  have maps : Set.MapsTo vec (trueShortTangentPoints f B Y) (repeatedAffineLinePoints F B ∪ Z) := by
    rintro a ⟨on,width,y,ny,wy,pair⟩
    by_cases line : vec a ∈ repeatedAffineLinePoints F B
    · exact Or.inl line
    apply Or.inr
    refine Set.mem_iUnion.mpr ⟨⟨y,ny,wy⟩,⟨⟨fun i ↦ (width i).1,fun i ↦ (width i).2⟩,?_⟩,line,?_⟩
    · change eval (ι ∘ a) (map ι f) = 0
      rw [← MvPolynomial.map_eval,on,map_zero]
    · change jetLinear (map ι f) (ι ∘ a) (ι ∘ y) = 0
      simpa only [jetLinear,map_sum,map_mul,map_zero,MvPolynomial.map_eval,← pderiv_map,Function.comp_apply]
        using congrArg ι pair
  refine ⟨Set.Finite.of_injOn maps inj.injOn all.1,?_⟩
  calc
    _ ≤ _ := Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj.injOn all.1)
    _ ≤ M*B+(H*Y^3)*(C*U) := all.2
    _ = M*B+(H*C)*(Y^3*U) := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) pos.le)
        (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg (pow_nonneg (zero_le_one.trans hY) _) un))

/-- True short tangencies with cutoff `B^(3/22-ζ)` contribute `O(B^(1+η))` points before averaging
over primes. -/
theorem CurveCountingInput.trueShortTangent_scale (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    {η ζ : ℝ} (hη : 0 < η) (hz : 0 ≤ ζ) (small : ζ ≤ 3/22) :
    ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ), ∀ f : Poly (𝓞 K) 3,
      let g := map (algebraMap (𝓞 K) K) f
      g.totalDegree = 3 → smoothTop g →
      CardBound (trueShortTangentPoints f B (B^(3/22-ζ))) (C*B^(1+η)) := by
  obtain ⟨C,hC,count⟩ := curvesIn.trueShortTangent_count K η hη
  refine ⟨2*C,by positivity,?_⟩
  intro B hB f g deg smooth
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have linear : B ≤ B^(1+η) := by
    simpa using Real.rpow_le_rpow_of_exponent_le one (by linarith : 1 ≤ 1+η)
  refine (count B hB _ (Real.one_le_rpow one (by linarith : 0 ≤ 3/22-ζ)) f deg smooth).weaken ?_
  rw [← Real.rpow_mul_natCast bp.le,← Real.rpow_add bp]
  have exp : (3/22-ζ)*(3:ℝ)+(1/2+η) ≤ 1+η := by linarith
  have terms := add_le_add linear (Real.rpow_le_rpow_of_exponent_le one exp)
  exact (mul_le_mul_of_nonneg_left terms hC.le).trans_eq (by ring)

abbrev trueTangentDirection_count (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).trueTangentDirection_count

abbrev trueShortTangent_count (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).trueShortTangent_count

abbrev trueShortTangent_scale (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).trueShortTangent_scale

end DimensionGrowth
