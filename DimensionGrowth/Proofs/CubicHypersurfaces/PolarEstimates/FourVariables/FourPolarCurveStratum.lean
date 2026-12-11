/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveOffsetEstimates
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarTernaryGraphs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarHigherPointwise
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The polar pencil estimates in singular codimension four's fourth displacement row, on the
original number-field weight at the retained prime. The bound includes the hypersurface of offsets
on which a ternary curve can have a line component. -/

public noncomputable section
open MvPolynomial Matrix NumberField Module Filter
open scoped Classical Topology
namespace DimensionGrowth

theorem fourPolar_fourthRow (top : Claim.topDegreeTwists) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K] (n b : ℕ)
    (ambient : n=b+6) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K))
      (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J.absNorm.Prime → I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → let red := Ideal.Quotient.mk J
      let f := map red F
      dimAtMost (singularCone (geometric f)) (b+1:ℕ) → ∀ h∈shiftPool (K:=K) n I B,
        1<(hessian f (red ∘ h)).rank → fourPolarSliceGeometry (geometric f) b (algebraMap _ _ ∘ (red ∘ h)) 3 →
        |corr F J B h|≤C*B^((n:ℝ)-11/5) := by
  have size : n=3+((b+2)+1) := by omega
  clear ambient
  subst n
  obtain ⟨D,d,p,graph⟩ := fourPolar_ternaryResidueGraphs b
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨C,cp,q,B₁,estimate⟩ := fourPolar_boundedGraphCorrelationFor K 3 (b+2) D d false fourPolarLineFreeTest
    (4/5) (6/5) (by norm_num) basis 1 le_rfl (fourPolar_curveOffsetEstimates top weil budget K basis)
  obtain ⟨B₂,threshold⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop (max p q:ℕ))
  refine ⟨C,cp,max B₁ B₂,?_⟩
  intro B high I J small big prime distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  have card : Fintype.card k=J.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have char : ringChar k=Fintype.card k := ringChar.eq_iff.mpr
    ((CharP.charP_iff_prime_eq_zero (card.symm ▸ prime)).mpr (Nat.cast_card_eq_zero k))
  have highChar : max p q<ringChar k := by
    rw [char,card]
    exact_mod_cast (threshold B ((le_max_right ..).trans high)).trans_le big.2.2.1
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nontriv : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  intro F hom red f size h inside rank shape
  have nz : polar f (red ∘ h)≠0 := by
    intro zero
    rw [←cubicHessianMap_apply (hom.map red)] at rank
    change 1<(quadricHessian k _ (polar f (red ∘ h))).rank at rank
    rw [zero,map_zero,rank_zero] at rank
    omega
  obtain ⟨W,nf,nq,smooth,dim,clean,E,ne,de,offset⟩ := graph k ((le_max_left ..).trans_lt highChar) f (red ∘ h)
    (hom.map red) nz size (by simpa [fourPolarSliceGeometry] using shape.2.1)
  have shift (i) : h i∈I ∧ integralWidth (h i:K) (1*B) := ⟨inside.1 i,inside.2.1 i,fun v ↦ by
    simpa using inside.2.2 i v⟩
  have bound := estimate B ((le_max_left ..).trans high) I J small big distinct ((le_max_right ..).trans_lt highChar) char.symm
    ψ nontriv F hom h shift W nf nq smooth dim clean E ne de offset
  have exponent : ((3+((b+2)+1):ℕ):ℝ)-11/5=(((b+2)+1:ℕ):ℝ)+4/5 := by push_cast;ring
  rw [exponent]
  exact bound

theorem fourPolar_ternarySliceBound (top : Claim.topDegreeTwists) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) : FourPolarTernarySliceBound := by
  intro K _ _ n b A η hn ambient ao loss
  obtain ⟨C,cp,B₀,fourth⟩ := fourPolar_fourthRow top weil budget K n b ambient
  refine ⟨C,0,max 1 B₀,?_⟩
  intro B high F f geo cod vertex free coeff
  have bo := (le_max_left ..).trans high
  refine ⟨1,one_ne_zero,by simp,?_⟩
  intro I J small big prime distinct avoid
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro red G redGeom strata active preserved h inside nonzero retained rank v skip i shape
  obtain ⟨e,dim,width⟩ := cod
  have size : dimAtMost (singularCone (geometric G)) (b+1:ℕ) := Or.inr ⟨e,preserved.trans dim,by omega⟩
  fin_cases i
  have cap := fourth B ((le_max_right ..).trans high) I J small big prime distinct.symm F
    (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1) size h inside rank shape
  change _≤C*B^((n:ℝ)-11/5+η)
  exact cap.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by linarith)) cp)

end DimensionGrowth
