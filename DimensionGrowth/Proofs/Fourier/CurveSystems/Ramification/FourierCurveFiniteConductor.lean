/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductorRank
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierRamificationRestriction
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateResidue

/-! Finite-quotient form of the degree-one conductor identity on the
coordinate-punctured projective line of the given integral model. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped WithZero
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option quotPrecheck false
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "K" => RatFunc (Alg k)
local notation "Ω" => GenericPoint (Alg k)
local notation "Fields" => FiniteGaloisIntermediateField (K) (Ω)
local notation "baseAction" => extendLattice (κ) Q.ρ

/-- For each nontrivial simple constituent, its first compact rank is tested
on one finite Galois representation, with the places determined by the input
coordinates. The quotient may be chosen for this constituent. -/
def DescendedCurveCohomology.finiteConductorTests : Prop :=
  let := Fintype.ofEquiv P D.boundary
  ∀ {M : Type} [AddCommGroup M] [Module (κ) M] [FiniteDimensional (κ) M]
    (σ : Representation (κ) (GeometricGroup (Alg k)) M) (A : GenericCurveLocalSystem (Alg k) D.u σ),
    GenericSubquotient (baseAction) σ → σ.IsIrreducible → (∃ g, σ g ≠ 1) →
    ∃ (N : Fields) (τ : Representation (κ) (Gal(N/(K))) M) (w : P → Valuation N ℤᵐ⁰),
      τ.comp (AlgEquiv.restrictNormalHom N) = σ ∧
      (∀ x, (Q.O x).comap (algebraMap N (Ω)) = (w x).valuationSubring) ∧
      (finrank (κ) ((fourierCompactModuleFunctor D.u (κ) 1).obj A.F) : ℝ) =
        (finrank (κ) M : ℝ) * (Nat.card (punctures (Alg k) D.u) - 2) +
          ∑ x, (quotientUpperSwan (K) (w (D.boundary.symm x)) τ).toReal

/-- Passage between the absolute and finite conductor tests, simultaneously
at every puncture, using the actual residual system on the same open curve. -/
theorem DescendedCurveCohomology.conductorTests_iff_finite : D.conductorTests ↔ D.finiteConductorTests := by
  let := Fintype.ofEquiv P D.boundary
  constructor
  · intro test M _ _ _ σ A occurs simple nt
    have : Finite M := Module.finite_of_finite (κ)
    have hcont := ((genericCurveLocalSystem_iff _ _ σ).mp ⟨A⟩).2
    obtain ⟨N,τ,w,factor,places⟩ := finiteLevelConductors σ hcont Q.O (fun x ↦ parameterPlace x.val)
      (fun x ↦ parameterPlace_surjective x.val) D.above (fun x ↦ coordinatePlaceResidue_closed x.val)
    refine ⟨N,τ,w,factor,fun x ↦ (places x).2.1,?_⟩
    simpa only [← fun x ↦ (places x).2.2] using test σ A occurs simple nt
  · intro test M _ _ _ σ A occurs simple nt
    obtain ⟨N,τ,w,factor,place,rank⟩ := test σ A occurs simple nt
    have cond (x : P) : coefficientSwan (Q.O x) σ = quotientUpperSwan (K) (w x) τ := by
      have := coordinatePlaceResidue_closed x.val
      apply coefficientSwan_eq_of_finiteHerbrand (Q.O x) N (w x) (place x)
        (fun t _ {_ _} le ↦ finiteRestriction_map_upper _ (parameterPlace x.val)
          (parameterPlace_surjective x.val) (D.above x) t le)
      rw [factor]
      exact Representation.Equiv.refl _
    simpa only [cond] using rank

/-- The integral curve clause with finite Galois conductor computations
on the nontrivial simple factors of the non-two-group residual images. -/
def IntegralCurveFiniteConductorModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range → D.finiteConductorTests

theorem descentModels_of_finiteConductorModels (models : IntegralCurveFiniteConductorModels E) :
    IntegralCurveDescentModels E := by
  apply descentModels_of_conductorModels
  intro k _ _ P L odd
  obtain ⟨Q,D,tests⟩ := models k P L odd
  exact ⟨Q,D,fun h ↦ D.conductorTests_iff_finite.mpr (tests h)⟩

end DimensionGrowth.Fourier
