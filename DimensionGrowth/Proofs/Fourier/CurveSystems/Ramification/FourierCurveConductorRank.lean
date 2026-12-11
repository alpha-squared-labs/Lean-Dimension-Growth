/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveTopCohomology
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierRepresentedCurveTop
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The top residual compact cohomology of the actual punctured line
and the degree-one rank in its conductor formula. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
local instance conductorRankEtaleEnoughInjectives (S : Type) [Ring S] (Y : Scheme.{0}) : EnoughInjectives (EtaleModules.{0,0} S Y) :=
  etaleModules_enoughInjectives.{0,0} S Y

section OpenCurve
variable {S K : Type} [Field S] [Finite S] [CharP S 2] [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {W : Type} [AddCommGroup W] [Module S W] {ρ : Representation S (GeometricGroup K) W}
    (A : GenericCurveLocalSystem K j ρ)
local notation "B" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X" => (B).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "x₀" => curveGeometricGenericPoint K j
local notation "D" => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (B) (X) (x₀) S
local notation "monodromy" => (D).functor.obj ⟨liftedResidualSystem A.F,A.lisse⟩

/-- The represented geometric coinvariants control the actual second
compact group of the open curve. -/
theorem GenericCurveLocalSystem.compactTwo_of_coinvariants [Finite (punctures K j)]
    (vanish : Subsingleton (Stacks.Trace.coinvariants
      (finiteTypeContinuousModuleRepresentation S _ (monodromy)))) :
    Subsingleton ((fourierCompactModuleFunctor j S 2).obj A.F) := by
  let := Fintype.ofFinite S
  obtain ⟨n, -, hn⟩ := FiniteField.card S 2
  have invCard : ((Fintype.card S : ℕ) : K) ≠ 0 := by
    rw [hn, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ (NeZero.ne _)
  have : NeZero ((Fintype.card S : ℕ) : K) := ⟨invCard⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Fintype.card S)
  let := lineIntegral K
  let := lineProper K
  have := lineSmooth K
  have : Smooth (lineBase K) := SmoothOfRelativeDimension.smooth 1 _
  let h := representedCompactTwoCoinvariants (lineBase K) (lineDimension K) S (B) (X) (x₀)
    (isUnit_iff_ne_zero.mpr invCard) hζ j (Set.toFinite _) (monodromy)
  exact (h.injective.comp (A.compactRepresentationEquiv 2).injective).subsingleton

/-- For a nontrivial irreducible residual system the second compact
cohomology of the original open vanishes, by the comparison of Stacks 03VK. -/
theorem GenericCurveLocalSystem.compactTwo_of_irreducible [Finite (punctures K j)]
    (simple : ρ.IsIrreducible) (nontrivial : ∃ g, ρ g ≠ 1) :
    Subsingleton ((fourierCompactModuleFunctor j S 2).obj A.F) := by
  exact A.compactTwo_of_coinvariants (A.geometricCoinvariants_of_irreducible simple nontrivial)

end OpenCurve

section Integral
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
local notation "κ" => IsLocalRing.ResidueField Q.R

/-- The conductor formula in degree one for the nontrivial simple residual
constituents of this descended integral lattice. -/
def DescendedCurveCohomology.conductorTests : Prop :=
  let := Fintype.ofEquiv P D.boundary
  ∀ {M : Type} [AddCommGroup M] [Module (κ) M] [FiniteDimensional (κ) M]
    (σ : Representation (κ) (GeometricGroup (Alg k)) M) (A : GenericCurveLocalSystem (Alg k) D.u σ),
    GenericSubquotient (extendLattice (κ) Q.ρ) σ → σ.IsIrreducible → (∃ g, σ g ≠ 1) →
    (finrank (κ) ((fourierCompactModuleFunctor D.u (κ) 1).obj A.F) : ℝ) =
      (finrank (κ) M : ℝ) * (Nat.card (punctures (Alg k) D.u) - 2) +
        ∑ x, (coefficientSwan (Q.O (D.boundary.symm x)) σ).toReal

/-- Only the first compact rank remains in the residual Euler formula. -/
theorem DescendedCurveCohomology.firstRankTests_of_conductorTests (odd : ringChar k ≠ 2)
    (tests : D.conductorTests) : D.firstRankTests := by
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  let := Fintype.ofEquiv P D.boundary
  intro M _ _ _ σ A occurs simple nontrivial
  have := A.compactTwo_of_irreducible simple nontrivial
  simpa only [Module.finrank_zero_of_subsingleton (M := (fourierCompactModuleFunctor D.u (κ) 2).obj A.F),
    Nat.cast_zero, zero_add] using tests σ A occurs simple nontrivial

/-- Integral models with the first compact rank given by the local Swan
conductors for simple residual factors of non-2-group images. -/
def IntegralCurveConductorModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range → D.conductorTests

theorem descentModels_of_conductorModels (models : IntegralCurveConductorModels E) :
    IntegralCurveDescentModels E := by
  apply descentModels_of_firstRankModels
  intro k _ _ P L odd
  obtain ⟨Q,D,test⟩ := models k P L odd
  exact ⟨Q,D,fun h ↦ D.firstRankTests_of_conductorTests odd (test h)⟩

end Integral
end DimensionGrowth.Fourier
