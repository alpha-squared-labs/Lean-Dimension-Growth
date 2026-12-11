/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFewPunctureKernel
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalTwoPunctureFormula
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductorRank
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor

/-! Euler–Poincaré for the original shared integral curve on a projective
line with at most two punctures with prime-to-characteristic residual monodromy. -/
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

/-- Every nontrivial simple constituent with prime-to-characteristic residual
monodromy satisfies the rank test on a line with at most two punctures. -/
theorem CommonConductorCover.lowerRank_of_atMostTwo_primeToChar
    {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
    (T : CommonConductorCover Q)
    {V : Type} [AddCommGroup V] [Module (IsLocalRing.ResidueField Q.R) V]
    [FiniteDimensional (IsLocalRing.ResidueField Q.R) V]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) V}
    (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ)
    (simple : σ.IsIrreducible) (nt : ∃ g, σ g ≠ 1) (oddChar : ringChar k ≠ 2)
    [Finite (punctures (Alg k) D.u)] (few : Nat.card (punctures (Alg k) D.u) ≤ 2) (prime : ¬ringChar k ∣ σ.ker.index) :
    T.lowerRank D A h := by
  classical
  by_cases two : Nat.card (punctures (Alg k) D.u) = 2
  · let := Fintype.ofFinite (punctures (Alg k) D.u)
    have card : Fintype.card (Option Unit) = Fintype.card (punctures (Alg k) D.u) := by
      simpa only [Nat.card_eq_fintype_card] using (show Nat.card (Option Unit) = _ by simpa using two.symm)
    exact T.lowerRank_of_twoPunctures_primeToChar D A h simple nt oddChar (Fintype.equivOfCardEq card) prime
  · have hprime : ¬ringChar (Alg k) ∣ σ.ker.index := by rwa [← Algebra.ringChar_eq k (Alg k)]
    obtain ⟨g,hg⟩ := nt
    exact (hg (GenericCurveLocalSystem.trivial_of_atMostOne_primeToChar D.u A (by omega) hprime g)).elim

/-- For an original descended integral curve system the at-most-two-puncture formula
holds in every rank, including nonsimple representations and extensions.
Only the whole residual monodromy index is tested. -/
theorem DescendedCurveCohomology.curveFormula_of_atMostTwo_primeToChar
    {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)} {L : E.curveSystem k P}
    {Q : CurveReduction E L} (D : DescendedCurveCohomology Q) (odd : ringChar k ≠ 2)
    (few : P.card ≤ 2)
    (prime : ¬ringChar k ∣ (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).ker.index) : CurveFormula E L := by
  obtain ⟨C⟩ := D.commonConductorCover
  apply D.curveFormula_of_irreducible odd
  apply D.irreducibleTests_iff_firstRank.mpr
  apply D.firstRankTests_of_conductorTests odd
  let := Fintype.ofEquiv P D.boundary
  intro M _ _ _ σ A h simple nt
  have cop : ¬ringChar k ∣ σ.ker.index :=
    fun div ↦ prime (div.trans (Subgroup.index_dvd_of_le h.ker_le))
  have small : Nat.card (punctures (Alg k) D.u) ≤ 2 := by
    rw [← Nat.card_congr D.boundary]
    simpa using few
  have lower := C.lowerRank_of_atMostTwo_primeToChar D A h simple nt odd small cop
  simp_rw [C.swan_eq_lowerSum D h]
  exact lower

end DimensionGrowth.Fourier
