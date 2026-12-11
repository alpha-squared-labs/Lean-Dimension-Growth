/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryProjective
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOriginalReduction
public import DimensionGrowth.DependencyTypes

/-! The count for a large ternary quadratic block in the original relative projective height, at all widths
and with every vertex over each fixed number field. -/

public noncomputable section
namespace DimensionGrowth

theorem largeTernaryBlock_of_originalRows (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget)
    (rowsAt : ∀ m n, 7 ≤ m → LargeTernaryArithmeticRows m n) : Claim.largeTernaryBlock :=
  largeTernaryBlock_of_shapeCertificates (fun K _ _ m n hm _ ↦ largeTernary_originalReductionCertificate K n m hm)
    good budget rowsAt

theorem largeTernaryBlock_proved : Claim.largeTernaryBlock :=
  largeTernaryBlock_of_originalRows (goodReduction_of_primeIdealEstimates numberFieldPrimeEstimates)
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) largeTernary_residueRows

/-- The count for a large ternary quadratic block, using the regular-centre rows and scalar projection on the
original residue frame, then the two prime windows on the original lattice. -/
theorem largeTernaryBlock_of_manuscriptInputs : Inference.largeTernaryBlock referenceEtale :=
  fun _ _ projection budget good centre ↦
    largeTernaryBlock_of_originalRows good budget.2 (largeTernary_residueRows_of_inputs centre projection)

end DimensionGrowth
