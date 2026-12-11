/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveCommutativeMonodromy
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveTrivializedSummands
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveRestrictedCharacters
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveRestrictedCharacters

/-! In the conductor test a simple residual constituent with odd monodromy
and a rational two-puncture kernel cover is handled in arbitrary rank. -/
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

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
variable {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
    [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M}

theorem CommonConductorCover.lowerRank_of_oddRationalKernel
    (A : GenericCurveLocalSystem (Alg k) D.u σ) (h : GenericSubquotient (extendLattice (κ) Q.ρ) σ)
    (simple : σ.IsIrreducible) (nt : ∃ g, σ g ≠ 1) (oddChar : ringChar k ≠ 2)
    (tame : ∀ x : P, ArtinSchreierInfinity.lowerGroup (RatFunc (Alg k)) (C.w x) 1 ≤ (C.action h).ker)
    (down : Option Unit ≃ punctures (Alg k) D.u) (compactification : A.RationalTwoPunctureKernel)
    (odd : Odd σ.ker.index) : C.lowerRank D A h := by
  have : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero oddChar)⟩
  have := A.compactOne_of_oddRationalKernel simple nt odd down compactification
  apply (C.lowerRank_iff_of_tame D h A tame).mpr
  have card : Nat.card (punctures (Alg k) D.u) = 2 := by rw [←Nat.card_congr down,Finite.card_option]; simp
  rw [finrank_zero_of_subsingleton,card]
  norm_num

theorem CommonConductorCover.lowerRank_of_commutativeRationalKernel
    (A : GenericCurveLocalSystem (Alg k) D.u σ) (h : GenericSubquotient (extendLattice (κ) Q.ρ) σ)
    (simple : σ.IsIrreducible) (nt : ∃ g, σ g ≠ 1) (oddChar : ringChar k ≠ 2)
    (tame : ∀ x : P, ArtinSchreierInfinity.lowerGroup (RatFunc (Alg k)) (C.w x) 1 ≤ (C.action h).ker)
    (down : Option Unit ≃ punctures (Alg k) D.u) (compactification : A.RationalTwoPunctureKernel)
    (comm : ∀ g v, Commute (σ g) (σ v)) : C.lowerRank D A h :=
  C.lowerRank_of_oddRationalKernel D A h simple nt oddChar tame down compactification
    (odd_kernelIndex_of_commutative_irreducible σ simple comm)

/-- Integral descent models and lower-rank bounds for the residual constituents
outside the odd-index rational two-puncture case with trivial first lower
ramification action. The finite coefficient system, descended cohomology
and conductor cover are shared by the reduction. -/
def IntegralCurveRemainingTwoPunctureTests (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q) (C : CommonConductorCover Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
      ∀ {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
        [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
        (σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M)
        (A : GenericCurveLocalSystem (Alg k) D.u σ) (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ),
        σ.IsIrreducible → (∃ g, σ g ≠ 1) → ¬IsCoordinateCharacter (P := P) σ →
        ¬IsGeometricAffineCharacter (P := P) σ → ¬IsRestrictedCoordinateCharacter (P := P) σ →
        ¬(Odd σ.ker.index ∧ Nonempty (Option Unit ≃ punctures (Alg k) D.u) ∧
          A.RationalTwoPunctureKernel ∧ ∀ x : P, ArtinSchreierInfinity.lowerGroup (RatFunc (Alg k))
            (C.w x) 1 ≤ (C.action h).ker) → C.lowerRank D A h

theorem descentModels_of_remainingTwoPunctureTests
    (models : IntegralCurveRemainingTwoPunctureTests E) : IntegralCurveDescentModels E := by
  apply descentModels_of_remainingRestrictedConductorModels
  intro k _ _ P L odd
  obtain ⟨Q,D,C,tests⟩ := models k P L odd
  refine ⟨Q,D,C,?_⟩
  intro wild M _ _ _ σ A h simple nt coord aff res
  by_cases ok : Odd σ.ker.index ∧ Nonempty (Option Unit ≃ punctures (Alg k) D.u) ∧
    A.RationalTwoPunctureKernel ∧ ∀ x : P, ArtinSchreierInfinity.lowerGroup (RatFunc (Alg k))
      (C.w x) 1 ≤ (C.action h).ker
  · exact C.lowerRank_of_oddRationalKernel D A h simple nt odd ok.2.2.2 ok.2.1.some ok.2.2.1 ok.1
  · exact tests wild σ A h simple nt coord aff res ok

end DimensionGrowth.Fourier
