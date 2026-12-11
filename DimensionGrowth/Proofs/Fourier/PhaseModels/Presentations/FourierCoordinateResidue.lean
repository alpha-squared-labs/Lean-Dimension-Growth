/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilPunctureSwan
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanInfinityResidue
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The residue of each coordinate puncture is the geometric ground field. -/

public noncomputable section
open Polynomial IsLocalRing
namespace DimensionGrowth.Fourier
open FixedSquareEllipticOpen KloostermanPolynomialCover
variable {K : Type} [Field K]

/-- Residue at a finite point is evaluation at its affine coordinate;
at infinity it is the residue of a degree-zero rational function. -/
theorem coordinatePlaceResidue (x : Point K 2) :
    Nonempty (K ≃+* ResidueField (parameterPlace x).valuationSubring) := by
  classical
  by_cases h : x = kloostermanInfinity K
  · rw [parameterPlace, ite_eq_left h]
    exact ⟨RingEquiv.ofBijective _ infinityResidue_constants⟩
  · rw [parameterPlace, ite_eq_right h]
    let a := x.rep 0 / x.rep 1
    let p := affineParameterPrime a
    change Nonempty (K ≃+* ResidueField (p.valuation (RatFunc K)).valuationSubring)
    rw [← p.valuationSubringAtPrime_eq_valuationSubring]
    let O := Localization.subalgebra.ofField (RatFunc K) _ p.asIdeal.primeCompl_le_nonZeroDivisors
    let : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O p.asIdeal
    have := p.isMaximal
    exact ⟨(Polynomial.quotientSpanXSubCAlgEquiv a).symm.toRingEquiv.trans
      (IsLocalization.AtPrime.equivQuotMaximalIdeal p.asIdeal O).toRingEquiv⟩

/-- Over the algebraic closure, the residue hypothesis of geometric
Herbrand restriction holds at every coordinate puncture. -/
theorem coordinatePlaceResidue_closed [IsAlgClosed K] (x : Point K 2) :
    IsAlgClosed (ResidueField (parameterPlace x).valuationSubring) :=
  IsAlgClosed.of_ringEquiv K _ (coordinatePlaceResidue x).some

end DimensionGrowth.Fourier
