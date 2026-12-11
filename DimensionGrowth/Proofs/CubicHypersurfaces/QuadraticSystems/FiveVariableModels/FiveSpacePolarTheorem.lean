/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceDescendedRadicalCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarQuotient
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Funext

/-! The full local eight-variable polar and small-radical alternative
on the coefficient and short-vertex range supplied by the quadric-span count in effective rank eight.
The compared height is the relative height over the fixed number field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Transfer both kinds of two-dimensional pencils to projective
points by one fixed dilation, chosen before the cubic and its flag. -/
theorem fiveSpaceSmallRadical_pairFlag (lattice : Claim.latticeMinima) (divide : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A₀ : ℝ) (one : 1 ≤ A₀) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (A : Submodule K (Vec K n)) (S H : Submodule (Alg K) (Vec (Alg K) n)) (r : ℕ),
        normalFlag (geometric F) (baseSpace A) S H r ∧ finrank (Alg K) S+3=n ∧ 0 < r ∧
        finrank K A+6=n ∧ planeHeight A ≤ A₀*B^2) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let coord := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,hm,transfer⟩ := projectiveBoxInCoordinates coord
  have mp := zero_lt_one.trans_le hm
  refine ⟨M,hm,?_⟩
  intro η pos
  obtain ⟨c,hc,count⟩ := fiveSpaceSmallRadical_pairFlagBox lattice divide K n hn A₀ η one pos
  refine ⟨c*M^((n:ℝ)-2+η),by positivity,?_⟩
  rintro F geo B big ⟨eff,cod,low,free,A,S,H,r,flag,sd,positive,ad,ht⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale : B ≤ M*B := le_mul_of_one_le_left bp.le hm
  have coeff : coeffHeight F ≤ A₀*(M*B)^A₀ := calc
    _ ≤ B^(19/25:ℝ) := low
    _ ≤ B^A₀ := Real.rpow_le_rpow_of_exponent_le bo (by linarith)
    _ ≤ (M*B)^A₀ := Real.rpow_le_rpow bp.le scale (zero_le_one.trans one)
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (mul_nonneg mp.le bp.le) _) one
  obtain ⟨inside,sing⟩ := normalFlag_descendedRadical geo.1 cod A flag sd
  have rank := smallRadical_polarRank F A inside
  have kernel : effective F+finrank K (kernelSpace F)=n := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
    exact (vertex_kernel_rank F).2
  have result := count F A (M*B) S H r geo eff (big.trans scale) free coeff ad
    (ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le scale 2) (zero_le_one.trans one)))
    sing (by omega) flag positive
  have proj := transfer F geo.1 B bo
  rw [show linearPullback coord.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (result.2.trans_eq ?_)⟩
  rw [Real.mul_rpow mp.le bp.le,mul_assoc]

/-- The polar test and the two possible dimensions of the descended
radical use one fixed radius for the short-vertex exclusion. -/
theorem eightVariablePolarTest_of_flagCounts (rect : Claim.eightWeightAlternatives)
    (frames : Claim.quotientMonomials) (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (divide : Claim.divisibilityOnFlag) : Claim.eightVariablePolarTest := by
  intro K _ _ n A₀ hn one
  obtain ⟨p,hp,polar⟩ := fiveSpacePolar_originalCount rect frames K n hn
  obtain ⟨m,hm,pair⟩ := fiveSpaceSmallRadical_pairFlag lattice divide K n hn A₀ one
  have line := fiveSpaceSmallRadicalLine_count frames boxes lattice lin K n hn A₀ one
  let M := max p m
  have hM : 1 ≤ M := hm.trans (le_max_right ..)
  refine ⟨M,hM,?_⟩
  intro η pos
  obtain ⟨c,hc,count⟩ := (polar.union (line.union pair)) η pos
  refine ⟨c,hc,?_⟩
  rintro F geo B big ⟨eff,_,cod,low,free,A,S,H,r,flag,sd,rank,test | ⟨U,base,height,dim⟩⟩
  all_goals
    have bp : 0 ≤ B := by linarith
    have smaller {t : ℝ} (le : t ≤ M) : shortFree F (t*B) := fun v hv ↦ free v
      ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right le bp)⟩
    apply count F geo B big
  · exact Or.inl ⟨eff,cod,low,smaller (le_max_left ..),A,S,H,r,flag,sd,test⟩
  · rw [base] at flag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at dim
    rcases dim with first | second
    · have original : shortFree F B := by simpa only [one_mul] using smaller hM
      exact Or.inr (Or.inl ⟨eff,cod,low,original,U,S,H,r,flag,sd,by omega,height⟩)
    · exact Or.inr (Or.inr ⟨eff,cod,low,smaller (le_max_right ..),U,S,H,r,flag,sd,by omega,by omega,height⟩)

end DimensionGrowth
