/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzContinuousCompactCohomology
import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceCoefficientExcision
import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveCompactificationBound
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts

/-! Cohomological dimension on the whole geometric parameter line for
the actual finite, integral and continuous compact character towers. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleLinearHom
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra

theorem binaryLineCompact_aboveTwo (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {R : Type} [CommRing R] (G : ModSheaf (Spec (.of (Polynomial K))) R)
    (a : ℕ) (ann : (2 : R)^a = 0) (d : ℕ) (hi : 2 < d) :
    Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) R d).obj G) := by
  let J := extensionByZero (parameterLineChart K) R
  have : IsProper (lineBase K) := lineProper K
  let X := AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian (lineBase K) }
  exact fourierModuleCohomology_zero_of_annihilator (J.obj G)
    (fourierSeparableCurve_binaryPowerBound (lineBase K) (lineDimension K).le a)
    (coefficientAnnihilator_of_ring _ (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ann)) hi

namespace ProjectivePencil
variable {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r) (i : ℕ)
    {S : Type} [Field S] [Finite S] [CharP S 2] (ψ : AddChar k S)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] [NeZero (2 : K)]
local notation "D" => P.wittDerivedCompactTower i ψ K
local notation "H" d:arg => DerivedCategory.homologyFunctor (ModuleCat.{1} ℤ_[2]) d
local instance (m : ℕ) : Algebra ℤ_[2] (wittCharacterLevel S m) := wittCharacterLevelScalars S m

omit [Finite S] in
theorem wittTwistedCompactAboveTwo (d m : ℕ) (hi : 2 < d) :
    Subsingleton ((P.wittTwistedCompactTower i ψ K d).obj (op m)) :=
  binaryLineCompact_aboveTwo K _ (m+1) (wittCharacterLevel_ann S m) d hi

theorem wittDerivedCompactAboveTwo (L : DerivedCategory (ModuleCat.{1} ℤ_[2]))
    (limD : IsDerivedLimit (D) L) (d : ℕ) (hi : 2 < d) : IsZero ((H (d : ℤ)).obj L) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨_,proj⟩ := P.wittContinuousCompact_milnor i ψ K L limD
  obtain ⟨e,_⟩ := proj t
  apply e.isZero_iff.mpr
  apply isZero_limit_of_forall_isZero
  intro m
  have := P.wittTwistedCompactAboveTwo i ψ K (t+1) m.unop hi
  exact ModuleCat.isZero_iff_subsingleton.mpr (P.wittCompactLevelDerivedEquiv i ψ K (t+1) m.unop).symm.injective.subsingleton

/-- For a nontrivial twist the H² vanishing and the curve dimension bound
give zero in every degree strictly above one. -/
theorem finiteTopVanishes.wittContinuousCompactAboveOne (top : P.finiteTopVanishes) (nt : ψ ≠ 1)
    (d : ℕ) (hi : 1 < d) : IsZero (P.wittContinuousCompactGroup i ψ K (d : ℤ)) := by
  rcases (by omega : d = 2 ∨ 2 < d) with rfl | h
  · exact top.wittContinuousCompactTwo P i ψ K nt
  · exact P.wittDerivedCompactAboveTwo i ψ K _ (P.wittContinuousCompact_isDerivedLimit i ψ K) d h

end ProjectivePencil
end DimensionGrowth.Katz
