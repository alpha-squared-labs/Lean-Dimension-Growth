/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCoinducedCharacterCompactRank
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierQuotientEulerCriterion
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularGeneratorComparison
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveFirstRankComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationCover
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveCompactCharacterComparisons
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualSheaf

/-! The geometric Euler–Poincaré formula on the original punctured line,
for every residue representation arising from its descended lattice. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q) (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Γ" => Gal(C.N/(RatFunc (Alg k)))
local notation "res" => (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N)

/-- On one unramified common cover the coinduced characters have the same
compact first rank at all equal-kernel pairs. -/
theorem CommonConductorCover.sameKernelFirstRanks
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker)
    (odd : ringChar k ≠ 2) : SameKernelFirstRankComparisons D C := by
  classical
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨B⟩ := exists_subgroupPermutationCover D C descends ⊥
  apply B.firstRanks_of_generatorWeights D C odd
  intro H S _ _ _ χ h powers oddh A
  exact SubgroupPermutationCover.coinducedCharacterFirstRank D C B S H χ h powers oddh A

private theorem characterTestsOnCover
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2) :
    InducedCurveCharacterTests D C :=
  inducedCurveCharacterTests_of_sameKernelCompactComparisons D C descends odd
    ((sameKernelFirstRankComparisons_iff_compact D C odd).mp (C.sameKernelFirstRanks D descends odd))

/-- Every realization of any residual representation of this unramified quotient
satisfies the geometric conductor identity on the original open. -/
theorem CommonConductorCover.quotientEulerPoincare
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (A : FDRep (κ) (Γ)) (L : GenericCurveLocalSystem (Alg k) D.u (A.ρ.comp (res))) :
    letI := Fintype.ofEquiv P D.boundary
    L.eulerPoincare (Q.O ∘ D.boundary.symm) := by
  let := Fintype.ofEquiv P D.boundary
  apply (C.eulerDefect_eq_zero_iff D descends odd A L).mp
  have zero := C.eulerDefect_zero_of_characterTests D descends odd
    (characterTestsOnCover D C descends odd)
  exact DFunLike.congr_fun zero (residualClass A)

/-- The rational and integral comparisons in a descended curve model give the
compactly supported Euler–Poincaré formula for every monodromy group and puncture. -/
theorem DescendedCurveCohomology.eulerPoincare (D : DescendedCurveCohomology Q)
    (odd : ringChar k ≠ 2) : CurveFormula E T := by
  obtain ⟨C,ker⟩ := D.exists_faithfulConductorCover
  have descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤
      (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N).ker := ker ▸ D.unramified
  exact D.curveFormula_of_inducedCharacterTests C descends odd
    (characterTestsOnCover D C descends odd)

/-- Lattices and their geometric cohomology comparisons on the original marked
line, without an additional Euler or conductor identity. -/
def OriginalCurveLatticeModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (T : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ Q : CurveReduction E T, Nonempty (DescendedCurveCohomology Q)

/-- The original descent obligation is equivalent to the existence of its
integral representation and comparisons. The residue formula is a theorem. -/
theorem descentModels_iff_originalCurveLattices : IntegralCurveDescentModels E ↔ OriginalCurveLatticeModels E := by
  constructor
  · intro h k _ _ P T odd
    obtain ⟨Q,D,_⟩ := h k P T odd
    exact ⟨Q,⟨D⟩⟩
  · intro h k _ _ P T odd
    obtain ⟨Q,⟨D⟩⟩ := h k P T odd
    exact ⟨Q,D,fun _ ↦ D.residueFormula_iff.mp (Q.residueFormula_iff_curveFormula.mpr (D.eulerPoincare odd))⟩

end DimensionGrowth.Fourier
