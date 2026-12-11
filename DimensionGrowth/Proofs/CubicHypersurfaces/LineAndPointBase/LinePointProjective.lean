/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointIntegralBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LineAndPointsOriginalHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShortFreeCount
import all DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LineAndPointsOriginalHeights

/-! The original height over every fixed number field in the five- and
six-output subfamilies of the count with a base line and isolated points, including arbitrary original
vertices. The residual equivalence isolates the four-output middle range. -/
public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

private theorem scale {K : Type} [Field K] [NumberField K] {n f : ℕ} {F : Poly K n} {a : K}
    {P : NormalForms (Alg K) 4 f → Prop} (geo : geoForm 3 F) (nz : a≠0)
    (family : singularCodim F 3 ∧ geomNormal F 4 f P) :
    singularCodim (a • F) 3 ∧ geomNormal (a • F) 4 f P := by
  obtain ⟨⟨d,dim,total⟩,shape⟩ := family
  have same : singularCone (geometric (a • F))=singularCone (geometric F) := by
    ext x
    simp [singularCone,geometric,smul_eq_C_mul,nz]
  exact ⟨⟨d,same ▸ dim,total⟩,geomNormal_cubic_scale geo.1 nz shape⟩

variable (good : Claim.goodReduction) (budgetArith : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (support : Claim.fourNormalRows)
    (diagonal : Claim.fourNormalSingle)

include good budgetArith difference gauss base ι orth fourier support diagonal

/-- Six outputs give the sharp exponent without epsilon in every original dimension. -/
theorem sixSharp (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 6 (fun M ↦ lineAndPoints M.base)) := by
  by_cases room : 6+4≤n
  · apply sharp_of_scaledIntegralBoxes K n _ scale
    intro A one
    obtain ⟨c,pos,_,_,B₀,box⟩ := integralBox good budgetArith difference gauss base ι orth fourier support diagonal
      6 (by decide) le_rfl K n room A 1 one le_rfl
    exact ⟨c,pos,B₀,fun B large F hom width geo shape ↦ box B large F hom width geo shape.1 shape.2 (Or.inl le_rfl)⟩
  refine ⟨1,one_pos,?_⟩
  rintro F _ B _ ⟨_,M,⟨L,onto,_⟩,_⟩
  exact (room (by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto)).elim

/-- The four-output sharp short-free count when every nonzero affine level has dimension at most one. -/
theorem fourSmallShortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) :
    ∃ R≥(1:ℝ),sharp K n (fun F B ↦ (singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ lineAndPoints M.base ∧ ∀ y≠0,affineDim (M.fiber y)≤1)) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (R*B)) := by
  apply shortFreeSharp_of_integralBoxes K n ten _ scale
  intro A one
  obtain ⟨c,pos,R,ro,B₀,box⟩ := integralBox_of_small good budgetArith difference gauss base ι orth fourier support diagonal
    4 le_rfl (by decide) K n (by omega) 2 A (by norm_num) one
  exact ⟨c,pos,R,ro,B₀,fun B large F hom width geo shape coeff free ↦
    box B large F hom width geo shape.1 shape.2 (Or.inr ⟨ten,coeff,free⟩)⟩

/-- On the five-output short-free, small-coefficient range the original
height bound is sharp in all ambient dimensions at least ten. -/
theorem fiveShortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) :
    ∃ R≥(1:ℝ),sharp K n (fun F B ↦ (singularCodim F 3 ∧ geomNormal F 4 5 (fun M ↦ lineAndPoints M.base)) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (R*B)) := by
  apply shortFreeSharp_of_integralBoxes K n ten _ scale
  intro A one
  obtain ⟨c,pos,R,ro,B₀,box⟩ := integralBox good budgetArith difference gauss base ι orth fourier support diagonal
    5 le_rfl (by decide) K n (by omega) 2 A (by norm_num) one
  exact ⟨c,pos,R,ro,B₀,fun B large F hom width geo shape coeff free ↦
    box B large F hom width geo shape.1 shape.2 (Or.inr ⟨ten,coeff,free⟩)⟩

theorem fiveMiddle : linePointsFiveMiddle := by
  intro K _ _ n lo _
  obtain ⟨R,ro,count⟩ := fiveShortFree good budgetArith difference gauss base ι orth fourier support diagonal K n lo
  refine ⟨R,ro,count.withEpsilon.monoFamily ?_⟩
  rintro F B _ ⟨cod,⟨shape,_⟩,_,upper,free⟩
  exact ⟨⟨cod,shape⟩,upper.le,free⟩

/-- With the established sevenfold and single-line estimates the full
five-output family satisfies the original relative height bound. -/
theorem fiveProjective (seven : Claim.cubicSevenfolds) (single : Claim.fiveOutputsOneLine)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 5 linePointSystem) :=
  linePoint_allHeights seven K 5 (by decide) le_rfl (linePoints_fiveFree single
    (fiveMiddle good budgetArith difference gauss base ι orth fourier support diagonal) K) n

theorem iff_fourMiddle (seven : Claim.cubicSevenfolds) (single : Claim.fiveOutputsOneLine)
    (six : Claim.geometricSingularPlane) : Claim.lineAndIsolatedPoints ↔ linePointsFourMiddle := by
  rw [lineAndIsolatedPoints_iff_originalRanges seven single six]
  exact and_iff_left (fiveMiddle good budgetArith difference gauss base ι orth fourier support diagonal)

end DimensionGrowth.LinePoint
