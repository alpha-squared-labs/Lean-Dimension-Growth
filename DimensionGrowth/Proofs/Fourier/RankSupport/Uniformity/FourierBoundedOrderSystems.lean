/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalOrderSystems

/-! A common bound on ordinary cohomology across all original precisions,
and the levelwise middle support conditions, under the Fourier equivalence. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (B : BigEtaleSite.{0})
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "A" n:arg => characterOrderLevel ι ψ (n+1)
local notation "P" n:arg => vectorBoundedConstructible k m (A n)
local notation "R" => fun n ↦ originalOrderBoundedRestrict k m ι ψ (Nat.le_succ n)
local notation "G" => originalOrderSystemTransform k m B ι ψ j
local notation "D" => OriginalOrderSystem k m ι ψ

/-- All levels admit one pair of ordinary cohomological bounds. -/
@[expose] def uniformlyBoundedOrderSystem : ObjectProperty (D) :=
  fun X ↦ ∃ a b : ℤ, ∀ n, (X.level n).obj.IsGE a ∧ (X.level n).obj.IsLE b

instance : (uniformlyBoundedOrderSystem k m ι ψ).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    obtain ⟨a,b,h⟩ := h
    refine ⟨a,b,fun n ↦ ?_⟩
    let t := (P n).ι.mapIso ((CoefficientSystem.evaluation n).mapIso e)
    let d i := (DerivedCategory.Plus.homologyFunctor _ i).mapIso t
    exact ⟨(DerivedCategory.Plus.isGE_iff ..).mpr (fun i hi ↦
      ((DerivedCategory.Plus.isGE_iff ..).mp (h n).1 i hi).of_iso (d i).symm),
      (DerivedCategory.Plus.isLE_iff ..).mpr (fun i hi ↦
      ((DerivedCategory.Plus.isLE_iff ..).mp (h n).2 i hi).of_iso (d i).symm)⟩

private theorem uniform_forward (X : (D)) (h : uniformlyBoundedOrderSystem k m ι ψ X) :
    uniformlyBoundedOrderSystem k m ι ψ ((G).obj X) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a-m,b+m,fun n ↦ normalizedVector_amplitude k m (originalOrderCharacter ι ψ n)
    B (fourierOriginLift k) j (X.level n).obj a b (h n).1 (h n).2⟩

include odd nt in
/-- Preservation and reflection of boundedness with bounds independent of precision. -/
theorem originalOrderSystem_uniformBounded_iff (X : (D)) :
    uniformlyBoundedOrderSystem k m ι ψ ((G).obj X) ↔ uniformlyBoundedOrderSystem k m ι ψ X := by
  refine ⟨fun h ↦ ?_,uniform_forward k m B ι ψ j X⟩
  obtain ⟨a,b,square⟩ := uniform_forward k m B ι ψ j _ h
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  let c := Katz.finiteCharacterResidue ι ψ
  refine ⟨a,b,fun n ↦ ?_⟩
  obtain ⟨⟨⟨l,lo⟩,⟨u,hi⟩⟩,co⟩ := (X.level n).property
  let d := (u-l).toNat
  let z := normalizedVectorSquare_vanishes_iff k m (originalOrderCharacter ι ψ n) B (fourierOriginLift k) j
    IsCofiltered.nonempty.some (originalOrderCharacter_sum c odd nt n) (originalOrder_cardUnit c odd n)
    (X.level n).obj l d ((DerivedCategory.Plus.isGE_iff ..).mpr lo)
    ((DerivedCategory.Plus.isLE_iff ..).mpr fun i h ↦ hi i (by dsimp [d] at h; omega)) (fun i _ _ ↦ co i)
  exact ⟨(DerivedCategory.Plus.isGE_iff ..).mpr (fun i hi ↦ (z i).mp ((DerivedCategory.Plus.isGE_iff ..).mp (square n).1 i hi)),
    (DerivedCategory.Plus.isLE_iff ..).mpr (fun i hi ↦ (z i).mp ((DerivedCategory.Plus.isLE_iff ..).mp (square n).2 i hi))⟩

/-- Uniformly bounded systems with universal coefficient reductions. -/
abbrev boundedUniversalOrderSystems : ObjectProperty (D) :=
  uniformlyBoundedOrderSystem k m ι ψ ⊓ CoefficientSystem.hasUniversalReductions (R)

/-- Fourier and its inverse preserve the bounded universal-reduction systems. -/
@[expose] def originalOrderBoundedUniversalEquivalence :
    (boundedUniversalOrderSystems k m ι ψ).FullSubcategory ≌ (boundedUniversalOrderSystems k m ι ψ).FullSubcategory := by
  have := originalOrderSystemTransform_isEquivalence k m B ι ψ j odd nt
  have (n : ℕ) := originalOrderVectorTransform_isEquivalence k m B j ι ψ odd nt n
  apply (G).asEquivalence.congrFullSubcategory
  funext X
  exact propext (and_congr (originalOrderSystem_uniformBounded_iff k m B ι ψ j odd nt X)
    (CoefficientSystem.transform_universal_iff _ _ _ X))

end DimensionGrowth.Fourier
