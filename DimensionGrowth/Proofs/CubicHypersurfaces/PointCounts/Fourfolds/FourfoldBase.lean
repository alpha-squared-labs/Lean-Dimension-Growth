/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldBaseWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.CubicConeDescent

/-! The count for cubic cones with base dimension at most four, including arbitrary vertex rank
and the original relative height. In nine or more variables the low-height six-variable base can
be counted on an eight-variable quotient. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem fourfoldBase_shortQuotient (frames : Claim.quotientMonomials) (lattices : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (a : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (F : Poly K ((a+1)+8)), geoForm 3 F → effective F = 6 →
      ∀ B : ℝ, 1 ≤ B → coeffHeight F ≤ B^(5/6:ℝ) →
      ∃ (P : Poly K 8) (Q : Vec K ((a+1)+8) →ₗ[K] Vec K 8), Function.Surjective Q ∧
        (∀ x, eval x F = eval (Q x) P) ∧ relMinimum (LinearMap.ker Q) (a+1) ≤ M*B := by
  obtain ⟨A,hA,frame⟩ := frames K ((a+1)+8) 6
  obtain ⟨c,hc,minima⟩ := lattices K ((a+1)+8)
  have posA := zero_lt_one.trans hA
  let D := c*A*A^(7/2:ℝ)
  have unit : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hc hA.le) (Real.one_le_rpow hA.le (by norm_num))
  have posD := zero_lt_one.trans_le unit
  refine ⟨2*D,by positivity,?_⟩
  intro F geo rank B hB low
  have bp := zero_lt_one.trans_le hB
  obtain ⟨G,w,hw⟩ := frame F geo rank
  obtain ⟨L,onto,values,height⟩ := sixVariableQuotient_vertexHeight hA.le geo rank hw
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kernelRank : finrank K (LinearMap.ker L) = a+3 := by omega
  have exponent : (coeffHeight F)^(7/2:ℝ) ≤ B^(35/12:ℝ) := calc
    _ ≤ (B^(5/6:ℝ))^(7/2:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le low (by norm_num)
    _ = _ := by rw [← Real.rpow_mul bp.le]; norm_num
  have product : (∏ i : Fin (finrank K (LinearMap.ker L)), relMinimum (LinearMap.ker L) (i.val+1)) ≤
      D*B^(35/12:ℝ) := calc
    _ ≤ c*planeHeight (LinearMap.ker L) := (minima _).2.1
    _ ≤ c*(A*(A*coeffHeight F)^(7/2:ℝ)) := mul_le_mul_of_nonneg_left height (zero_le_one.trans hc)
    _ = D*(coeffHeight F)^(7/2:ℝ) := by
      rw [Real.mul_rpow posA.le (show 0 ≤ coeffHeight F from (Height.mulHeight_pos _).le)]
      dsimp [D]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left exponent posD.le
  have third := (minimumTail_pow_le_product (LinearMap.ker L) kernelRank (by decide)).trans product
  have cap : relMinimum (LinearMap.ker L) (a+1) ≤ D*B := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (mul_nonneg posD.le bp.le)
    refine third.trans ?_
    rw [mul_pow]
    apply mul_le_mul _ _ (Real.rpow_nonneg bp.le _) (pow_nonneg posD.le _)
    · simpa using pow_le_pow_right₀ unit (by decide : 1 ≤ 3)
    · exact (Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (35/12:ℝ) ≤ (3:ℕ))).trans_eq
        (Real.rpow_natCast B 3)
  obtain ⟨P,Q,sur,factors,short⟩ := shortQuotient_of_minimum (r := a+1) (m := 8) L G
    (by omega) (mul_nonneg posD.le bp.le) cap
  exact ⟨P,Q,sur,fun x ↦ (values x).trans (factors x),by rwa [mul_assoc]⟩

/-- The full inference, including forms with fewer than four variables.
One free coordinate supplies the downward implication for these cases. -/
theorem basesThroughFour_of_shortQuotient (coarse : Claim.coarseCoefficientCutoff)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (surface : Claim.surfaceBase)
    (three : Claim.threefoldBase) (fourfolds : Claim.cubicFourfolds) (fivefolds : Claim.cubicFivefolds)
    (sixfolds : Claim.cubicSixfolds) (quotient : Claim.shortVertexQuotient)
    (frames : Claim.quotientMonomials) (lattices : Claim.latticeMinima) (boxes : Claim.boxesAndGrid) :
    Claim.basesThroughFour := by
  intro K _ _ n
  by_cases small : n ≤ 4
  · have allFour : withEpsilon K 4 (fun _ _ ↦ True) := (surface K 4).monoFamily
      fun F _ _ _ ↦ ⟨le_rfl,effective_le_variables F⟩
    have descend (r : ℕ) (h : withEpsilon K (r+1) (fun _ _ ↦ True)) :
        withEpsilon K r (fun _ _ ↦ True) := fun ε hε ↦ cubicEstimate_descend_freeCoordinate boxes K r ε (h ε hε)
    have all := Nat.decreasingInduction (motive := fun r _ ↦ withEpsilon K r (fun _ _ ↦ True))
      (fun r _ ↦ descend r) allFour small
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  by_cases five : n = 5
  · subst n
    exact (three K 5).monoFamily fun F _ _ _ ↦ ⟨le_rfl,effective_le_variables F⟩
  by_cases six : n = 6
  · subst n
    have all : withEpsilon K 6 (fun _ _ ↦ True) := fun ε hε ↦
      cubicEstimate_of_variety (d := 4) (fourfolds K 5 ε hε)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  by_cases seven : n = 7
  · subst n
    have all : withEpsilon K 7 (fun _ _ ↦ True) := fun ε hε ↦
      cubicEstimate_of_variety (d := 5) (fivefolds K 6 ε hε)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  have allEight : withEpsilon K 8 (fun _ _ ↦ True) := fun ε hε ↦
    cubicEstimate_of_variety (d := 6) (sixfolds K 7 ε hε)
  by_cases eight : n = 8
  · subst n
    exact allEight.monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨a,rfl⟩ : ∃ a, n = (a+1)+8 := ⟨n-9, by omega⟩
  obtain ⟨M,pos,short⟩ := fourfoldBase_shortQuotient frames lattices K a
  have divide := quotient K (a+1) 8 (by decide) (fun _ ↦ True) M pos
    (allEight.monoFamily fun _ _ _ _ ↦ trivial)
  have threshold : 6 - 3*Real.sqrt 3 < 5/6 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (31/18:ℝ)^2 < 3)]
  intro ε hε
  obtain ⟨C,hC,count⟩ := ((three K ((a+1)+8)).union ((nonnormal K ((a+1)+8)).union
    ((coarse K ((a+1)+8) (5/6) threshold).union divide))) ε hε
  refine ⟨C,hC,?_⟩
  intro F geo B hb family
  apply count F geo B hb
  by_cases lower : effective F ≤ 5
  · exact Or.inl ⟨by omega,lower⟩
  by_cases bad : singularCodim F 1
  · exact Or.inr (Or.inl ⟨by omega,Or.inl bad⟩)
  by_cases high : B^(5/6:ℝ) ≤ coeffHeight F
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,bad,high⟩))
  obtain ⟨P,Q,sur,values,bound⟩ := short F geo (by omega) B (by linarith) (le_of_not_ge high)
  exact Or.inr (Or.inr (Or.inr ⟨P,Q,trivial,sur,values,bound⟩))

end DimensionGrowth
