/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricPrecisionRestriction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldSquareCohomology

/-! Geometric normalized Fourier on bounded universal lattices on the Ω-coordinate space,
and its rationalization over every finite extension of the character coefficient field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard padicIntAlgebraOfRat
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ)
    (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E]
local notation "A" n:arg => extensionIntegerLevel E n
local notation "C" n:arg => vectorBoundedConstructible Ω m (A n)
local notation "R" => extensionLatticeRestrict Ω m E
local notation "P" => extensionBoundedLattices Ω m E

variable (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (inc : characterCoefficientField ι ψ ≤ E) (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "χ" n:arg => extensionIntegerCharacter ι ψ E inc n
local notation "F" => fun n ↦ fieldBoundedCoordinateFourier k Ω m (χ n) B (fourierOriginLift k) j
local notation "σ" => fun n ↦ extensionGeometricCoordinateFourierRestrict k Ω m B ι ψ E inc j (Nat.le_succ n)
local notation "G" => CoefficientSystem.transform (R) (F) (σ)
local notation "bound" => extensionUniformBounds Ω m E

private theorem geometricBoundedForward (X : CoefficientSystem (R)) (hx : bound X) : bound ((G).obj X) := by
  obtain ⟨a,b,h⟩ := hx
  exact ⟨a-m,b+m,fun n ↦ fieldCoordinateFourier_amplitude k Ω m (χ n)
    B (fourierOriginLift k) j (X.level n).obj a b (h n).1 (h n).2⟩

include odd nt in
/-- The transform preserves and reflects bounds uniform in the precision. -/
theorem extensionGeometricFourier_uniformBounds_iff (X : CoefficientSystem (R)) : (bound ((G).obj X)) ↔ (bound X) := by
  refine ⟨fun h ↦ ?_,geometricBoundedForward k Ω m E B ι ψ inc j X⟩
  obtain ⟨a,b,square⟩ := geometricBoundedForward k Ω m E B ι ψ inc j _ h
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  refine ⟨a,b,fun n ↦ ?_⟩
  have z := fieldCoordinateSquare_vanishes_iff k Ω m (χ n) B (fourierOriginLift k) j
    IsCofiltered.nonempty.some (extensionIntegerCharacter_sum ι ψ E inc odd nt n)
    (extensionIntegerCardUnit ι ψ E inc odd n) (X.level n)
  exact ⟨(DerivedCategory.Plus.isGE_iff ..).mpr (fun i hi ↦ (z i).mp ((DerivedCategory.Plus.isGE_iff ..).mp (square n).1 i hi)),
    (DerivedCategory.Plus.isLE_iff ..).mpr (fun i hi ↦ (z i).mp ((DerivedCategory.Plus.isLE_iff ..).mp (square n).2 i hi))⟩

/-- The normalized finite-level functors assemble to an equivalence of
bounded universal lattices over this extension's integer ring. -/
def extensionGeometricLatticeFourierEquivalence : (P).FullSubcategory ≌ (P).FullSubcategory := by
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  have (n : ℕ) : ((F) n).IsEquivalence := fieldBoundedCoordinateFourier_isEquivalence k Ω m (A n) (χ n)
    B (fourierOriginLift k) j IsCofiltered.nonempty.some (extensionIntegerCharacter_sum ι ψ E inc odd nt n)
    (extensionIntegerCardUnit ι ψ E inc odd n)
  have := CoefficientSystem.transform_isEquivalence (R) (F) (σ)
  apply (G).asEquivalence.congrFullSubcategory
  funext X
  exact propext (and_congr (extensionGeometricFourier_uniformBounds_iff k Ω m E B ι ψ inc j odd nt X)
    (CoefficientSystem.transform_universal_iff _ _ _ X))

local notation "T" => extensionGeometricLatticeFourierEquivalence k Ω m E B ι ψ inc j odd nt
instance extensionGeometricLatticeFourier_additive : (T).functor.Additive where
  map_add {X Y f g} := by
    have (n : ℕ) : ((F) n).Additive := by
      let χn := χ n
      let o := fourierOriginLift k
      let ex := fieldVectorPairingKernel_exact k Ω m (A n) χn B o
      have := ex.1
      have := ex.2.1
      have := ex.2.2
      have : (fieldCoordinateFourier k Ω m (A n) χn B o j).Additive := by
        unfold fieldCoordinateFourier fieldCoordinateIntegral integralTransform etaleModuleDerivedTensorRight
        infer_instance
      exact ⟨fun {X Y f g} ↦ (C n).ι.map_injective
        ((fieldCoordinateFourier k Ω m (A n) χn B o j).map_add (f := f.hom) (g := g.hom))⟩
    exact (P).ι.map_injective ((G).map_add (f := f.hom) (g := g.hom))

/-- Fourier acts on the rational category over the same extension for all
nontrivial characters with values in that extension. -/
def extensionGeometricRationalFourierEquivalence : extensionRationalSystems Ω m E ≌ extensionRationalSystems Ω m E :=
  binaryLocalizedEquivalence (T).functor

local notation "Q" => (binaryDenominators (P).FullSubcategory).Q

/-- The rational transform on this extension has the actual transformed
integral tower as its lattice, naturally in the input lattice. -/
def extensionGeometricRationalFourierLatticeSquare :
    (Q) ⋙ (extensionGeometricRationalFourierEquivalence k Ω m E B ι ψ inc j odd nt).functor ≅ (T).functor ⋙ (Q) :=
  binaryLocalizedEquivalenceComparison (T).functor

end DimensionGrowth.Fourier
