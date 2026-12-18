/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalLastPlane
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSelectedPlane
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalDenseGrid
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import DimensionGrowth.DependencyTypes

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalAssembly
public import DimensionGrowth.Sharp.EightLinear
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayAssembly
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOriginalHeight
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalOriginalHeight
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSevenMiddle
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencySupports
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSmallRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSevenAverage
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularFrequencies
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LargeCodimensionTwoSpan
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShortFreeCount
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MovingRadicalAssembly. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpPencil


open RegularRadical in
theorem regularTable (K : Type) [Field K] [NumberField K] (n : ℕ) :
    RegularRadical.residueCertificate K n 7 := by
  have z := remainingCentreRows_of_deletedRays 7 (deletedRayRows_proof 7 le_rfl)
  have y := nonzeroRows_of_remainingCentres 7 le_rfl z
  exact residueCertificate_of_ordinaryRows K n 7 le_rfl (ordinaryRows_of_nonzeroCentres n 7 le_rfl y)

open MovingRadical in
theorem movingTable (K : Type) [Field K] [NumberField K] (n : ℕ) :
    MovingRadical.residueCertificate K n 7 := by
  have a := finalFree_of_lastPlane lastPlaneRows_proof
  have b := remainingFree_of_final 7 le_rfl (by decide) a
  have c := smallPrincipal_of_free 7 le_rfl (by decide) b
  have d := pendingPrincipal_of_small 7 le_rfl c
  have e := narrowPrincipal_of_pending 7 le_rfl d
  have f := principalRows_of_narrow 7 le_rfl e
  have g := nonzeroCentreRows_of_principal 7 le_rfl f
  exact residueCertificate_of_ordinaryRows K n 7 le_rfl (ordinaryRows_of_nonzeroCentres 7 le_rfl g)

theorem ordinaryTable (projection : Claim.projectScalarStrata) (poles : Claim.pencilRows) :
    RegularPencil.effectiveNonoppositeRows 7 := by
  apply Pencil.nonoppositeRows_seven projection poles _ Pencil.sevenRegularAverage_proved
  convert Pencil.smallPairExceptional_of_normalFrequencies Pencil.regularPlane_frequencySupports
    7 1 (by decide) (by decide) using 1
  norm_num

open MovingRadical in
theorem movingBox (K : Type) [Field K] [NumberField K] (j : ℕ) (ten : 10 ≤ j) :
    ∃ M≥(1:ℝ),sharp K j (fun F B ↦ pencilCase F 7 (fun P ↦ ¬P.regularModRadical) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  have raw := shortFreeSharp_of_integralBoxes K j ten (fun F ↦ pencilCase F 7 (fun P ↦ ¬P.regularModRadical))
    (fun geo nz branch ↦ RegularPencil.pencilCase_scale geo.1 nz branch)
  have small : ∃ M≥(1:ℝ),sharp K j (fun F B ↦ pencilCase F 7 (fun P ↦ ¬P.regularModRadical) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
    apply raw
    intro A oneA
    obtain ⟨c,cp,T,boxes⟩ := MovingRadical.integralBox K j 7 ten le_rfl (by omega) (movingTable K j) 2 A (by norm_num) oneA
    refine ⟨c,cp,A,oneA,T,?_⟩
    intro B high F hom width g geo branch coeff free
    exact boxes B high F hom width geo branch (fun _ ↦ ⟨coeff,free⟩)
  exact small

open RegularRadical in
theorem regularBox (K : Type) [Field K] [NumberField K] (j : ℕ) (ten : 10 ≤ j) :
    ∃ M≥(1:ℝ),sharp K j (fun F B ↦ pencilCase F 7 Pencil.positiveRegularKernel ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  have raw := shortFreeSharp_of_integralBoxes K j ten (fun F ↦ pencilCase F 7 Pencil.positiveRegularKernel)
    (fun geo nz branch ↦ RegularPencil.pencilCase_scale geo.1 nz branch)
  have small : ∃ M≥(1:ℝ),sharp K j (fun F B ↦ pencilCase F 7 Pencil.positiveRegularKernel ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
    apply raw
    intro A oneA
    obtain ⟨c,cp,T,boxes⟩ := RegularRadical.integralBox K j 7 ten le_rfl (by omega) (regularTable K j) 2 A (by norm_num) oneA
    refine ⟨c,cp,A,oneA,T,?_⟩
    intro B high F hom width g geo branch coeff free
    exact boxes B high F hom width geo branch (fun _ ↦ ⟨coeff,free⟩)
  exact small

end DimensionGrowth.SharpPencil
