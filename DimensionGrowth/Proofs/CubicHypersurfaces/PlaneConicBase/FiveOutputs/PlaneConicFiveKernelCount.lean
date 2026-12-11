/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveDifferenceClasses
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import Mathlib.Algebra.MvPolynomial.Funext

/-! Original-height counts for a small four-normal kernel when low-rank
differences off the distinguished hyperplane preserve a hyperplane section. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The low-rank condition is imposed on the span of actual differences of zeros
in each occupied fibre off the canonical hyperplane. -/
structure SingularKernelFibres {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (U H : Submodule K (Vec K n)) (m : ℕ) : Prop where
  kernelDim : finrank K U+m=n
  hyperplaneDim : finrank K H+1=n
  singular : (U : Set _) ⊆ singularCone F
  differences : ∀ (Z : Set (Vec K n)), (∀ x∈Z,eval x F=0) → ∀ p∈Z, p∉H →
    let P := quotientFibreSpan U Z p
    (∀ h∈P,(hessian F h).rank≤2) → finrank K P+6≤n ∧ ∃ H',invariantSection F H' P

abbrev PlaneConicKernelFibres {K : Type} [Field K] {n : ℕ} (F : Poly K n) :=
  SingularKernelFibres F (planeConicNormalKernel F) (planeConicHessianHyperplane F) 4

theorem SingularKernelFibres.zeroBox_count (K : Type) [Field K] [NumberField K] (n m : ℕ) (hn : 10≤n)
    (D ε : ℝ) (one : 1≤D) (ep : 0<ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (U H : Submodule K (Vec K n)) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
      2≤B → coeffHeight F≤B → shortFree F B → SingularKernelFibres F U H m →
      planeHeight U≤D*B^(((n:ℝ)+2)/2-m) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨c,cp,count⟩ := singularPolarClasses_half_subset K n m hn D ε one ep
  obtain ⟨d,dp,sectionBound⟩ := cubicHyperplane_zeroBox K n
  refine ⟨c+d,by positivity,?_⟩
  intro F U H B geo normal two coeff short fibres height
  let Z := {x∈zeroBox F B | x∉H}
  have box : Z⊆zeroBox F B := fun _ hx ↦ hx.1
  have outside := count F U B Z box geo normal two coeff short fibres.kernelDim fibres.singular height (by
    intro p hp P low _
    obtain ⟨dim,inv⟩ := fibres.differences Z (fun _ hx ↦ hx.1.2) p hp hp.2 low
    exact ⟨dim,fun _ ↦ inv⟩)
  have big : 1≤B := by linarith
  have inside := sectionBound F H B geo fibres.hyperplaneDim big
  have full := (outside.union inside).subset (show zeroBox F B ⊆ Z ∪ {x∈zeroBox F B | x∈H} from
    fun x hx ↦ (em (x∈H)).elim (fun h ↦ Or.inr ⟨hx,h⟩) (fun h ↦ Or.inl ⟨hx,h⟩))
  apply full.weaken
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big
    (show (n:ℝ)-2≤n-2+ε by linarith)) dp.le)

/-- The coefficient height is unrestricted. The short-vertex radius and
the implied constant are uniform in the conic, its frame and its cubic residual. -/
theorem SingularKernelFibres.smallKernel_shortFree (K : Type) [Field K] [NumberField K] (n m : ℕ) (hn : 10≤n)
    (hm : 2*m≤n+2) (D : ℝ) (unit : 1≤D) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (∃ U H,SingularKernelFibres F U H m ∧ planeHeight U≤D*B^(((n:ℝ)+2)/2-m)) ∧ shortFree F (M*B)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,one,project⟩ := projectiveBoxInCoordinates I
  refine ⟨M,one,?_⟩
  have sub : withEpsilon K n (fun F B ↦ ¬singularCodim F 1 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      (∃ U H,SingularKernelFibres F U H m ∧ planeHeight U≤D*B^(((n:ℝ)+2)/2-m)) ∧ shortFree F (M*B)) := by
    intro ε ep
    obtain ⟨c,cp,count⟩ := SingularKernelFibres.zeroBox_count K n m hn D ε unit ep
    have mp := zero_lt_one.trans_le one
    refine ⟨c*M^((n:ℝ)-2+ε),by positivity,?_⟩
    rintro F geo B two ⟨normal,coeff,⟨U,H,shape,height⟩,short⟩
    have bp : 0<B := by linarith
    have grow : B≤M*B := le_mul_of_one_le_left bp.le one
    have pos : 2*(m:ℝ)≤n+2 := by exact_mod_cast hm
    have cap := height.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow
      (show 0≤((n:ℝ)+2)/2-m by linarith)) (zero_le_one.trans unit))
    have upper : coeffHeight F≤B := coeff.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤B)
      (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one _))
    have box := count F U H (M*B) geo normal (two.trans grow) (upper.trans grow) short shape cap
    have points := project F geo.1 B (by linarith)
    rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
    refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (box.2.trans_eq ?_)⟩
    rw [Real.mul_rpow mp.le bp.le,mul_assoc]
  apply ((strongCoefficientCutoff_proved K n).union ((nonnormalOrPlaneCubicBase_proved K n).union sub)).monoFamily
  rintro F B geo ⟨shape,short⟩
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  by_cases bad : singularCodim F 1
  · exact Or.inr (Or.inl ⟨by omega,Or.inl bad⟩)
  exact Or.inr (Or.inr ⟨bad,le_of_not_ge high,shape,short⟩)

theorem PlaneConicKernelFibres.zeroBox_count (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (D ε : ℝ) (one : 1≤D) (ep : 0<ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
      2≤B → coeffHeight F≤B → shortFree F B → PlaneConicKernelFibres F →
      planeHeight (planeConicNormalKernel F)≤D*B^(((n:ℝ)-6)/2) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨C,cp,count⟩ := SingularKernelFibres.zeroBox_count K n 4 hn D ε one ep
  refine ⟨C,cp,?_⟩
  intro F B geo normal two coeff short fibres height
  exact count F _ _ B geo normal two coeff short fibres (by
    rwa [show ((n:ℝ)+2)/2-(4:ℕ)=((n:ℝ)-6)/2 by push_cast; ring])

theorem PlaneConicKernelFibres.smallKernel_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (D : ℝ) (unit : 1≤D) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      PlaneConicKernelFibres F ∧
      planeHeight (planeConicNormalKernel F)≤D*B^(((n:ℝ)-6)/2) ∧ shortFree F (M*B)) := by
  obtain ⟨M,hm,count⟩ := SingularKernelFibres.smallKernel_shortFree K n 4 hn (by omega) D unit
  refine ⟨M,hm,count.monoFamily ?_⟩
  rintro F B _ ⟨fibres,height,short⟩
  exact ⟨⟨_,_,fibres,by rwa [show ((n:ℝ)+2)/2-(4:ℕ)=((n:ℝ)-6)/2 by push_cast; ring]⟩,short⟩

theorem planeConicFive_rankThree_kernelFibres {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3)
    (shape : geomNormal F 4 5 (fun Q ↦ Q.vanishesOnPlaneConic 3)) : PlaneConicKernelFibres F := by
  obtain ⟨A,G,L,sym,rank,cubic,sur,form,_,_,_,dimU,dimH,sing,free,ker,cut⟩ :=
    planeConicFive_rankThree_canonicalKernelFrame F hom shape
  exact ⟨dimU,dimH,sing,fun Z zeros _ hp off low ↦
    planeConicFive_differenceSpace hom sym rank cubic sur form ker cut free Z zeros hp off low⟩

theorem planeConicFive_kernel_zeroBox (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (D ε : ℝ) (one : 1≤D) (ep : 0<ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
      2≤B → coeffHeight F≤B → shortFree F B → geomNormal F 4 5 (fun Q ↦ Q.vanishesOnPlaneConic 3) →
      planeHeight (planeConicNormalKernel F)≤D*B^(((n:ℝ)-6)/3) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨C,pos,count⟩ := PlaneConicKernelFibres.zeroBox_count K n hn D ε one ep
  refine ⟨C,pos,?_⟩
  intro F B geo normal two coeff short shape height
  have lower : (10:ℝ)≤n := by exact_mod_cast hn
  exact count F B geo normal two coeff short (planeConicFive_rankThree_kernelFibres geo.1 shape)
    (height.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (zero_le_one.trans one)))

theorem planeConicFive_smallKernel_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (D : ℝ) (unit : 1≤D) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      geomNormal F 4 5 (fun Q ↦ Q.vanishesOnPlaneConic 3) ∧
      planeHeight (planeConicNormalKernel F)≤D*B^(((n:ℝ)-6)/3) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,count⟩ := PlaneConicKernelFibres.smallKernel_shortFree K n hn D unit
  refine ⟨M,one,fun ε pos ↦ ?_⟩
  obtain ⟨C,cp,bound⟩ := count ε pos
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨shape,height,free⟩
  have lower : (10:ℝ)≤n := by exact_mod_cast hn
  exact bound F geo B two ⟨planeConicFive_rankThree_kernelFibres geo.1 shape,height.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (zero_le_one.trans unit)),free⟩

end DimensionGrowth
