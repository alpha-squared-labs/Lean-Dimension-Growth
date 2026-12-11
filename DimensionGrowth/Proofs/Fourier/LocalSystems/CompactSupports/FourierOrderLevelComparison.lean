/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierUniversalReductionIsomorphisms
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCommonOrderTransform

/-! Comparisons of the normalized Fourier transform on rational systems from
independent identifications at all finite precisions. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] HasDerivedCategory.standard
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (B : BigEtaleSite.{0})
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "P" => boundedUniversalOrderSystems k m ι ψ
local notation "Q" => (binaryDenominators (P).FullSubcategory).Q
local notation "F" n:arg => boundedConstructibleVectorTransform k m (characterOrderLevel ι ψ ((n:ℕ)+1))
  (originalOrderCharacter ι ψ n) B (fourierOriginLift k) j
local notation "T" => originalOrderBoundedUniversalEquivalence k m B ι ψ j odd nt
local notation "E" => originalOrderRationalEquivalence k m B ι ψ j odd nt
local notation "S" => sharedRationalOrderEquivalence m ι ψ nt

/-- For bounded universal lattices, separately obtained identifications with
the Fourier transform at each precision can be made compatible with all
transition maps when the sets of identifications are finite. -/
theorem nonempty_orderSystemFourierIso_of_finiteLevels (X Y : (P).FullSubcategory)
    (finite : ∀ n, Finite (Y.obj.level n ≅ (F n).obj (X.obj.level n)))
    (compare : ∀ n, Nonempty (Y.obj.level n ≅ (F n).obj (X.obj.level n))) :
    Nonempty (Y ≅ (T).functor.obj X) := by
  let Z := (T).functor.obj X
  obtain ⟨e⟩ := (CoefficientSystem.nonempty_iso_iff_levels_of_finite
    (X := Y.obj) (Y := Z.obj) Y.property.2 Z.property.2 finite).mpr compare
  exact ⟨(P).isoMk e⟩

/-- The resulting comparison in the common rational Fourier category.
The compactification and character at every precision are those of the
normalized bounded constructible transform. -/
theorem nonempty_commonOrderFourierIso_of_finiteLevels (X Y : (P).FullSubcategory)
    (finite : ∀ n, Finite (Y.obj.level n ≅ (F n).obj (X.obj.level n)))
    (compare : ∀ n, Nonempty (Y.obj.level n ≅ (F n).obj (X.obj.level n))) :
    Nonempty ((S).functor.obj ((Q).obj Y) ≅
      (commonOrderFourierEquivalence k m ι B j ψ odd nt).functor.obj ((S).functor.obj ((Q).obj X))) := by
  obtain ⟨e⟩ := nonempty_orderSystemFourierIso_of_finiteLevels k m B ι ψ j odd nt X Y finite compare
  let c := binaryLocalizedEquivalenceComparison (T).functor
  exact ⟨(S).functor.mapIso ((Q).mapIso e ≪≫ (c.app X).symm ≪≫ (E).functor.mapIso ((S).unitIso.app ((Q).obj X)))⟩

end DimensionGrowth.Fourier
