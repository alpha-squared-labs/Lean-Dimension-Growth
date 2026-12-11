/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearConicReduction
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightHeightRange
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SevenHessianWidthCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightFullHessianTwoThirds
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics

/-! Original coefficient heights for the residual four-output conic in
`Claim.maximalLinearComponent`. The vertex quotient is taken over the ground number field, with
the possibly conjugate geometric normal system kept on that quotient. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

/-- The terminal family from the count for a maximal linear singular component, with arbitrary
original vertex. -/
abbrev fourOutputConicFamily {n : ℕ} (F : Poly K n) :=
  singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ M.vanishesOnPlaneConic 2)

/-- The four-output family stays outside both the seven-effective bound
and the five-output counts after any surjective presentation. -/
theorem fourOutputConic_effective_and_noFive {n : ℕ} {F : Poly K n} (shape : fourOutputConicFamily F) :
    effective F=8 ∧ ¬ geomNormal F 4 5 (fun _ ↦ True) := by
  obtain ⟨cod,M,model,_⟩ := shape
  have four := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod M model
  refine ⟨four,?_⟩
  rintro ⟨Q,five,_⟩
  have nine := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod Q five
  omega

/-- The open coefficient intervals remaining in ten and eleven original
coordinates. At a geometric Hessian of rank at least seven only the
ten-coordinate interval above `B^(4/7)` remains, and rank eight raises
the ten-coordinate threshold to `B^(2/3)`. -/
abbrev fourOutputConicMiddle (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  ∃ R≥(1:ℝ), withEpsilon K n (fun F B ↦ fourOutputConicFamily F ∧
    B^(((n-8:ℕ):ℝ)/5)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧
    ((∃ x, 7≤(hessian (geometric F) x).rank) → n=10 ∧ B^(4/7:ℝ)<coeffHeight F) ∧
    ((∃ x, 8≤(hessian (geometric F) x).rank) → B^(2/3:ℝ)<coeffHeight F) ∧ shortFree F (R*B))

private theorem fourOutputConic_presentation {n : ℕ} (F : Poly K n) (geo : geoForm 3 F) :
    fourOutputConicFamily F ↔ ∃ G : Poly K 8, (effective G=8 ∧ fourOutputConicFamily G) ∧
      presents F (fun x ↦ eval x G) := by
  constructor
  · rintro ⟨cod,M,model,conic⟩
    obtain ⟨G,_,full,codG,pres,orig⟩ := quaternaryNormal_groundQuotient geo cod M model
    exact ⟨G,⟨full,codG,M,pres,conic⟩,orig⟩
  · rintro ⟨G,⟨full,cod,shape⟩,L,onto,values⟩
    exact ⟨((surjectiveQuotient_singularGeometry L onto geo values).1 3).mpr cod,
      (geomNormal_iff_of_fullEffectiveQuotient (fun M : NormalForms (Alg K) 4 4 ↦
        M.vanishesOnPlaneConic 2) F G L onto values full).mpr shape⟩

private theorem smallerRadius {n : ℕ} {F : Poly K n} {B r s : ℝ} (le : r≤s) (pos : 0≤B)
    (free : shortFree F (s*B)) : shortFree F (r*B) :=
  fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le pos)⟩

private theorem fullHessianLower (n : ℕ) (lo : 10≤n) (hi : n≤11) :
    ∃ R≥(1:ℝ),withEpsilon K n (fun F B ↦ effective F=8 ∧
      (∃ x,8≤(hessian (geometric F) x).rank) ∧ coeffHeight F≤B^(2/3:ℝ) ∧ shortFree F (R*B)) := by
  rcases (show n=10 ∨ n=11 by omega) with rfl|rfl
  · exact eightFullHessian_ten_twoThirds K
  obtain ⟨R,one,all⟩ := eightEffective_sevenHessian_shortFree_atHeight K 11 lo hi
  refine ⟨R,one,fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := all ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B big ⟨eff,⟨x,rk⟩,low,free⟩
  exact count F geo B big ⟨eff,⟨x,(by decide : 7≤8).trans rk⟩,low.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)),free⟩

private theorem fourOutputConic_shortFree (n : ℕ) (large : 10≤n)
    (remaining : n≤11 → fourOutputConicMiddle K n) :
    ∃ R≥(1:ℝ), withEpsilon K n (fun F B ↦ fourOutputConicFamily F ∧ shortFree F (R*B)) := by
  have eff {F : Poly K n} (shape : fourOutputConicFamily F) : effective F=8 :=
    (fourOutputConic_effective_and_noFive shape).1
  by_cases fit : n≤11
  · obtain ⟨r,r₁,low⟩ := eightEffective_shortFree_lowerRange K n large fit
    obtain ⟨s,_,hess⟩ := eightEffective_sevenHessian_shortFree_atHeight K n large fit
    obtain ⟨t,_,mid⟩ := remaining fit
    obtain ⟨u,_,full⟩ := fullHessianLower (K:=K) n large fit
    let R := max (max r s) (max t u)
    have rr : r≤R := (le_max_left ..).trans (le_max_left ..)
    have sr : s≤R := (le_max_right ..).trans (le_max_left ..)
    have tr : t≤R := (le_max_left ..).trans (le_max_right ..)
    have ur : u≤R := (le_max_right ..).trans (le_max_right ..)
    refine ⟨R,r₁.trans rr,?_⟩
    intro ε pos
    obtain ⟨C,cp,count⟩ := ((strongCoefficientCutoff_proved K n).union
      (low.union (hess.union (full.union mid)))) ε pos
    refine ⟨C,cp,?_⟩
    rintro F geo B big ⟨shape,free⟩
    apply count F geo B big
    have bp : 0≤B := by linarith
    by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
    · exact Or.inl ⟨by omega,high⟩
    right
    by_cases cheap : coeffHeight F≤B^(((n-8:ℕ):ℝ)/5)
    · exact Or.inl ⟨eff shape,cheap,smallerRadius rr bp free⟩
    right
    by_cases paid : (∃ x,7≤(hessian (geometric F) x).rank) ∧ coeffHeight F≤B^(((n-8:ℕ):ℝ)/(7/2))
    · exact Or.inl ⟨eff shape,paid.1,paid.2,smallerRadius sr bp free⟩
    right
    by_cases eight : (∃ x,8≤(hessian (geometric F) x).rank) ∧ coeffHeight F≤B^(2/3:ℝ)
    · exact Or.inl ⟨eff shape,eight.1,eight.2,smallerRadius ur bp free⟩
    refine Or.inr ⟨shape,lt_of_not_ge cheap,lt_of_not_ge high,fun rank ↦ ?_,
      fun rank ↦ lt_of_not_ge (fun h ↦ eight ⟨rank,h⟩),smallerRadius tr bp free⟩
    have unpaid : B^(((n-8:ℕ):ℝ)/(7/2))<coeffHeight F := lt_of_not_ge (fun h ↦ paid ⟨rank,h⟩)
    rcases (show n=10 ∨ n=11 by omega) with rfl|rfl
    · exact ⟨rfl,by convert unpaid using 1; norm_num⟩
    · have le : B^(19/25:ℝ)≤B^(((11-8:ℕ):ℝ)/(7/2)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact (high (le.trans unpaid.le)).elim
  · obtain ⟨R,one,small⟩ := eightEffective_largeAmbient_shortFree boxesAndGrid_proved K n (by omega)
    refine ⟨R,one,((strongCoefficientCutoff_proved K n).union small).monoFamily ?_⟩
    rintro F B _ ⟨shape,free⟩
    by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
    · exact Or.inl ⟨by omega,high⟩
    · exact Or.inr ⟨eff shape,le_of_not_ge high,free⟩

/-- The original-height count of the four-output conic family is
equivalent to its indicated middle ranges in dimensions ten and eleven.
The sevenfold estimate is used only for the nine-coordinate initial case. -/
theorem fourOutputConic_iff_middle (seven : Claim.cubicSevenfolds) :
    (∀ (K : Type) [Field K] [NumberField K] (n : ℕ),withEpsilon K n (fun F _ ↦ fourOutputConicFamily F)) ↔
      ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),10≤n → n≤11 → fourOutputConicMiddle K n := by
  constructor
  · intro all K _ _ n _ _
    exact ⟨1,le_rfl,(all K n).monoFamily fun _ _ _ h ↦ h.1⟩
  · intro middle K _ _ n
    by_cases below : n<8
    · intro ε _
      refine ⟨1,zero_lt_one,?_⟩
      rintro F _ _ _ ⟨cod,M,model,_⟩
      have rank := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod M model
      have bound := effective_le_variables F
      omega
    by_cases eight : n=8
    · subst n
      have count : withEpsilon K 8 (fun _ _ ↦ True) := fun ε pos ↦
        cubicEstimate_of_variety (d:=6) (cubicSixfolds_proved K 7 ε pos)
      exact count.monoFamily fun _ _ _ _ ↦ trivial
    obtain ⟨a,rfl⟩ : ∃ a,n=8+a := ⟨n-8,by omega⟩
    let P (G : Poly K 8) := effective G=8 ∧ fourOutputConicFamily G
    have start : withEpsilon K 9 (fun _ _ ↦ True) := fun ε pos ↦
      cubicEstimate_of_variety (d:=7) (seven K 8 ε pos)
    have lift := fixedFamilyInduction K 8 1 P (by decide) (start.monoFamily fun _ _ _ _ ↦ trivial)
    refine (lift ?_ a (by omega)).monoFamily fun F _ geo h ↦ (fourOutputConic_presentation F geo).mp h
    intro j one
    let N := 8+j+1
    have large : 10≤N := by dsimp [N];omega
    obtain ⟨R,hr,count⟩ := fourOutputConic_shortFree (K:=K) N large (middle K N large)
    exact ⟨R,zero_lt_one.trans_le hr,count.monoFamily fun F _ geo h ↦
      ⟨(fourOutputConic_presentation F geo).mpr h.1,h.2⟩⟩

/-- In ten original coordinates the low and high ranges, including their
endpoints, admit a uniform estimate with arbitrary vertex height. -/
theorem fourOutputConic_ten_lowOrHigh (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] : withEpsilon K 10 (fun F B ↦ fourOutputConicFamily F ∧
      (coeffHeight F≤B^(2/5:ℝ) ∨ B^(19/25:ℝ)≤coeffHeight F ∨
        ((∃ x,7≤(hessian (geometric F) x).rank) ∧ coeffHeight F≤B^(4/7:ℝ)) ∨
        (∃ x,8≤(hessian (geometric F) x).rank) ∧ coeffHeight F≤B^(2/3:ℝ))) := by
  obtain ⟨r,one,low⟩ := eightEffective_shortFree_lowerRange K 10 (by decide) (by decide)
  obtain ⟨s,_,hess⟩ := eightEffective_sevenHessian_shortFree_atHeight K 10 (by decide) (by decide)
  obtain ⟨t,_,full⟩ := eightFullHessian_ten_twoThirds K
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε pos ↦
    cubicEstimate_of_variety (d:=7) (seven K 8 ε pos)
  let R := max r (max s t)
  have rr : r≤R := le_max_left ..
  have sr : s≤R := (le_max_left ..).trans (le_max_right ..)
  have tr : t≤R := (le_max_right ..).trans (le_max_right ..)
  have short := cubicCount_of_shortVertexLine 9 (by decide) base R (zero_lt_one.trans_le (one.trans rr))
  intro ε pos
  obtain ⟨C,cp,count⟩ := ((strongCoefficientCutoff_proved K 10).union (short.union (low.union (hess.union full)))) ε pos
  refine ⟨C,cp,?_⟩
  rintro F geo B big ⟨shape,height⟩
  apply count F geo B big
  by_cases free : shortFree F (R*B)
  · have rank := (fourOutputConic_effective_and_noFive shape).1
    have bp : 0≤B := by linarith
    rcases height with cheap|high|⟨minor,bound⟩|⟨minor,bound⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rank,by simpa using cheap,smallerRadius rr bp free⟩))
    · exact Or.inl ⟨by decide,high⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rank,minor,?_,smallerRadius sr bp free⟩)))
      convert bound using 1; norm_num
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rank,minor,bound,smallerRadius tr bp free⟩)))
  · exact Or.inr (Or.inl free)

/-- The count for a maximal linear singular component reduced to two coefficient intervals for the original
cubic and its original vertex lattice. -/
theorem maximalLinearComponent_iff_conicMiddle
    (small : Claim.basesThroughFive) (finite : Claim.finiteFourNormalBase)
    (plane : Claim.planeInBase) (skew : Claim.skewLinesOrConic)
    (points : Claim.lineAndIsolatedPoints) (line : Claim.singleLineSurfaceImage)
    (seven : Claim.cubicSevenfolds) : Claim.maximalLinearComponent ↔
      ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),10≤n → n≤11 → fourOutputConicMiddle K n :=
  (maximalLinearComponent_iff_fourOutputConic small finite plane skew points line).trans
    (fourOutputConic_iff_middle seven)

end DimensionGrowth
