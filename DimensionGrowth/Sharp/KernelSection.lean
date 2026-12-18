/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveFreeSection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
public import DimensionGrowth.Sharp.StrictPlane
import Mathlib.Tactic

/-! Exact endpoint. Adapted from PlaneConicFreeLinearFibres. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


abbrev slack : ℝ := 1/100000

private theorem conicFree_pairMinima (K : Type) [Field K] [NumberField K] (n : ℕ)
    (A : ℝ) (one : 1≤A) : ∃ C≥(1:ℝ),∀ (E : Submodule K (Vec K n)) (B : ℝ),
      2≤finrank K E → 0≤B → planeHeight E≤A*B^((finrank K E:ℝ)/2) →
      ∃ D≤E,finrank K D=2 ∧ relMinimum D 1*relMinimum D 2≤C*B ∧ relMinimum D 2≤C*B := by
  obtain ⟨c,hc,minima⟩ := latticeMinima K n
  let m := c*A
  have hm : 1≤m := one_le_mul_of_one_le_of_one_le hc one
  refine ⟨4*m,by linarith,?_⟩
  intro E B dim bp height
  have rank : finrank K E=2+(finrank K E-2) := by omega
  have raw := minimaPrefix_pow_le E rank
  rw [←rank] at raw
  have budget := (minima E).2.1.trans (mul_le_mul_of_nonneg_left height (zero_le_one.trans hc))
  rw [←mul_assoc] at budget
  have pair : (∏ i : Fin 2,relMinimum E (i.val+1))≤m*B := by
    apply le_of_pow_le_pow_left₀ (show finrank K E≠0 by omega) (mul_nonneg (zero_le_one.trans hm) bp)
    refine raw.trans ((pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (relMinimum_one_le E (by omega) i.isLt)) budget 2).trans ?_)
    have ex : (B^((finrank K E:ℝ)/2))^2=B^finrank K E := by
      rw [←Real.rpow_mul_natCast bp]
      push_cast
      rw [div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
    change (m*B^((finrank K E:ℝ)/2))^2≤(m*B)^finrank K E
    rw [mul_pow m _ 2,ex,mul_pow m B (finrank K E)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm dim) (pow_nonneg bp _)
  simp [Fin.prod_univ_succ] at pair
  obtain ⟨D,inside,rankD,first,last⟩ := firstTwoMinimaPlane E dim
  have dp := relMinimum_one_le D le_rfl (by omega)
  have dq := relMinimum_one_le D (by decide : 1≤2) (by omega)
  have both : relMinimum D 1*relMinimum D 2≤4*m*B := calc
    _ ≤ (2*relMinimum E 1)*(2*relMinimum E 2) := mul_le_mul first last (zero_le_one.trans dq) ((zero_le_one.trans dp).trans first)
    _ = 4*(relMinimum E 1*relMinimum E 2) := by ring
    _ ≤ _ := by linarith
  exact ⟨D,inside,rankD,both,(le_mul_of_one_le_left (zero_le_one.trans dq) dp).trans both⟩

theorem sectionCount (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n)
     :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (H E : Submodule K (Vec K n)) (B : ℝ), geoForm 3 F →
      ¬singularCodim F 1 → 2≤B → coeffHeight F≤B → shortFree F B →
      invariantSection F H E → 2≤finrank K E → planeHeight E≤B^((finrank K E:ℝ)/2-slack) →
      (∀ x u v,u∈E → v∈E → eval ((x+v)+u) F-eval (x+v) F=eval (x+u) F-eval x F) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2)) := by
  let η := slack / (3*n)
  have nine : (9:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have ep : 0 < η := by unfold η slack; positivity
  have tiny : η ≤ 1/100 := (div_le_iff₀ (by positivity : (0:ℝ)<3*n)).mpr (by unfold slack; linarith)
  obtain ⟨c,hc,choose⟩ := conicFree_pairMinima K n 1 le_rfl
  obtain ⟨C,cp,count⟩ := SharpPlane.strict_rankZero latticeMinima divisibilityOnFlag K n (by omega) c η hc ep tiny
  refine ⟨C,cp,?_⟩
  intro F H E B geo singular two coeff short inv dim height diff
  have large : 1≤B := by linarith
  have bp : 0 < B := zero_lt_one.trans_le large
  have rankLe : (finrank K E:ℝ) ≤ n := by exact_mod_cast E.finrank_le.trans_eq (finrank_fin_fun K)
  have budget : 3*(n:ℝ)*η=slack := by dsimp [η]; field_simp
  have price : planeHeight E ≤ 1*(B^(1-6*η))^((finrank K E:ℝ)/2) := by
    rw [one_mul,←Real.rpow_mul bp.le]
    apply height.trans
    apply Real.rpow_le_rpow_of_exponent_le large
    calc
      _ ≤ (finrank K E:ℝ)/2 - 3*(finrank K E:ℝ)*η := sub_le_sub_left
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rankLe (by norm_num : (0:ℝ) ≤ 3)) ep.le).trans_eq budget) _
      _ = _ := by ring
  obtain ⟨D,sub,rank,prod,width⟩ := choose E (B^(1-6*η)) dim (by positivity) price
  have grow : c*B^(1-6*η) ≤ c*B := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le large (by linarith : 1-6*η ≤ 1)).trans_eq (Real.rpow_one _)) (by linarith)
  obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height H inv.1
  obtain ⟨L,hL⟩ := invariantSection_polarFactorMap geo.1 inv a na ker
  let T := L.comp (Submodule.inclusion sub)
  have fact (u : D) : polar F u=linForm a*linForm (T u) := hL (Submodule.inclusion sub u)
  have upper : B≤c*B^c := calc
    _ ≤ B^c := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le large hc)
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans large) _) hc
  apply count F H E D a T B geo singular two (coeff.trans upper) inv short sub rank (prod.trans grow) (width.trans grow) prod ker fact
  intro u v hv
  obtain ⟨i,ni⟩ := Function.ne_iff.mp na
  let x : Vec K n := Pi.single i 1
  have nx : a ⬝ᵥ x≠0 := by simpa [x] using ni
  have on (y : Vec K n) (hy : y∈D) : a ⬝ᵥ y=0 :=
    show y∈(dotProductEquiv K _ a).ker from ker.symm ▸ inv.2.1 (sub hy)
  have here := invariantPolar_lineDifference F u a (T u) x (fact u) (on _ u.property)
  have there := invariantPolar_lineDifference F u a (T u) (x+v) (fact u) (on _ u.property)
  rw [diff x u v (sub u.property) (sub hv),dotProduct_add,on _ hv,add_zero,dotProduct_add] at there
  apply mul_left_cancel₀ nx
  linear_combination (here-there)/2

end DimensionGrowth.SharpKernel
