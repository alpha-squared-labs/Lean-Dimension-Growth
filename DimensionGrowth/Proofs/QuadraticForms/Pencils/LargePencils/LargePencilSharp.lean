/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilPrimeBox
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilScaledModel

/-! The sharp bound in the count for large regular binary pencils over a fixed number field. Reconstruction
of the cubic and the prime certificates use the original coordinates. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.RegularPencil

/-- For eight or more tangent variables the local table pays for every
vertex displacement. No short-vertex or coefficient-height restriction
occurs in the original projective count. -/
theorem sharp_of_nonopposite (m : ℕ) (wide : 8≤m) (localRows : effectiveNonoppositeRows m)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ pencilCase F m Pencil.regular) := by
  by_cases fit : m+2≤n
  · obtain ⟨p,c,pos,B₀,box⟩ := primeBox_of_nonopposite K m n (by omega) fit localRows
    apply sharp_of_scaledIntegralBoxes K n _ (fun geo nz h ↦ pencilCase_scale geo.1 nz h)
    apply cubicIntegralBox_of_residueEstimate (goodReduction_of_primeIdealEstimates numberFieldPrimeEstimates)
      K n p (fun _ _ F ↦ pencilCase F m Pencil.regular) (4/5) (6/5)
      (by norm_num) (by norm_num) (pencilCase_certificate m n K)
    refine ⟨c,pos,B₀,?_⟩
    intro B high I J small big apart
    let : J.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field J
    intro F hom nz char G geo pencil
    exact box B high I J small big apart F hom nz char geo pencil (Or.inl wide)
  refine ⟨1,one_pos,?_⟩
  intro F _ B _ pencil
  exact (fit (pencil.choose_spec.1 ▸ effective_le_variables F)).elim

/-- For fixed ambient dimension the uniform constant covers all admissible
widths, since the width plus two equals the effective rank of the cubic. -/
theorem sharp_widths (lo : ℕ) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (counts : ∀ m ≥ lo, sharp K n (fun F _ ↦ pencilCase F m Pencil.regular)) :
    sharp K n (fun F _ ↦ ∃ m ≥ lo, pencilCase F m Pencil.regular) := by
  let widths := (Finset.range (n+1)).filter (lo≤·)
  have atWidth (i : widths) := counts i.val (Finset.mem_filter.mp i.property).2
  choose C pos count using atWidth
  let total := ∑ i : widths, C i
  have nonneg : 0≤total := Finset.sum_nonneg fun i _ ↦ (pos i).le
  refine ⟨total+1,by linarith,?_⟩
  rintro F geo B two ⟨m,low,branch⟩
  have size := effective_le_variables F
  rw [branch.choose_spec.1] at size
  let i : widths := ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),low⟩⟩
  have upper : C i≤total := Finset.single_le_sum (fun j _ ↦ (pos j).le) (Finset.mem_univ i)
  exact (count i F geo B two branch).weaken (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (by linarith) _))

/-- The high-width part of `Claim.largeRegularPencil` for arbitrary vertex and all B ≥ 2, with
constant depending only on the fixed number field and original dimension. -/
theorem sharp_of_nine (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ ∃ m ≥ 9, pencilCase F m Pencil.regular) := by
  apply sharp_widths
  intro m wide
  exact sharp_of_nonopposite m (by omega) (Pencil.nonoppositeRows_of_nine Pencil.pencilRows_proof m wide) K n

end DimensionGrowth.RegularPencil
