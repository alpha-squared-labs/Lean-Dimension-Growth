/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFewPunctureFormula
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveTwoPunctureAssembly

/-! On a rational base with at most two punctures, prime-to-characteristic
residual monodromy suffices for the lower-rank bound on simple nontrivial
constituents. -/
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

/-- Integral descent models and lower-rank bounds for the residual constituents
outside both the prime-to-characteristic case with at most two punctures and
the odd-index tame rational two-puncture case. The finite coefficient system,
descended cohomology and conductor cover are shared by the reduction. -/
def IntegralCurveRemainingKernelTests (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q) (C : CommonConductorCover Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
      ∀ {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
        [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
        (σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M)
        (A : GenericCurveLocalSystem (Alg k) D.u σ) (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ),
        σ.IsIrreducible → (∃ g, σ g ≠ 1) → ¬IsCoordinateCharacter (P := P) σ →
        ¬IsGeometricAffineCharacter (P := P) σ → ¬IsRestrictedCoordinateCharacter (P := P) σ →
        ¬(Nat.card (punctures (Alg k) D.u) ≤ 2 ∧ ¬ringChar k ∣ σ.ker.index) →
        ¬(Odd σ.ker.index ∧ Nonempty (Option Unit ≃ punctures (Alg k) D.u) ∧
          A.RationalTwoPunctureKernel ∧ ∀ x : P, ArtinSchreierInfinity.lowerGroup (RatFunc (Alg k))
            (C.w x) 1 ≤ (C.action h).ker) → C.lowerRank D A h

theorem descentModels_of_remainingKernelTests (models : IntegralCurveRemainingKernelTests E) :
    IntegralCurveDescentModels E := by
  apply descentModels_of_remainingTwoPunctureTests
  intro k _ _ P L oddChar
  obtain ⟨Q,D,C,tests⟩ := models k P L oddChar
  refine ⟨Q,D,C,?_⟩
  intro wild M _ _ _ σ A h simple nt coord aff res old
  let := Fintype.ofEquiv P D.boundary
  by_cases tame : Nat.card (punctures (Alg k) D.u) ≤ 2 ∧ ¬ringChar k ∣ σ.ker.index
  · exact C.lowerRank_of_atMostTwo_primeToChar D A h simple nt oddChar tame.1 tame.2
  · exact tests wild σ A h simple nt coord aff res tame old

end DimensionGrowth.Fourier
