/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierTwoPunctureDeckGroup
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductorRank
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor

/-! Euler–Poincaré for the original shared integral curve on a twice-punctured
line with prime-to-characteristic residual monodromy. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections Stacks.EtaleCohomology Stacks.GroupCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite

variable {E : EtaleData}

/-- For an original descended integral curve system the two-puncture formula
holds in every rank, including nonsimple representations and extensions.
Only the whole residual monodromy index is tested. -/
theorem DescendedCurveCohomology.curveFormula_of_twoPunctures_primeToChar
    {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)} {L : E.curveSystem k P}
    {Q : CurveReduction E L} (D : DescendedCurveCohomology Q) (odd : ringChar k ≠ 2)
    (two : P.card = 2)
    (prime : ¬ringChar k ∣ (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).ker.index) : CurveFormula E L := by
  obtain ⟨C⟩ := D.commonConductorCover
  have card : Fintype.card (Option Unit) = Fintype.card P := by simp [two]
  let down := (Fintype.equivOfCardEq card).trans D.boundary
  apply D.curveFormula_of_irreducible odd
  apply D.irreducibleTests_iff_firstRank.mpr
  apply D.firstRankTests_of_conductorTests odd
  let := Fintype.ofEquiv P D.boundary
  intro M _ _ _ σ A h simple nt
  have cop : ¬ringChar k ∣ σ.ker.index :=
    fun div ↦ prime (div.trans (Subgroup.index_dvd_of_le h.ker_le))
  have lower := C.lowerRank_of_twoPunctures_primeToChar D A h simple nt odd down cop
  simp_rw [C.swan_eq_lowerSum D h]
  exact lower

end DimensionGrowth.Fourier
