/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedOrderSystems
import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems

/-! Middle support on uniformly bounded systems with universal reductions
at all precisions of the original character order. -/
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

instance {r t : ℕ} (h : r ≤ t) : (originalOrderBoundedRestrict k m ι ψ h).PreservesZeroMorphisms where
  map_zero X Y := by
    apply (P t).ι.map_injective
    exact ((etaleModuleRestrictScalars (originalOrderReduce ι ψ h) _).mapDerivedCategoryPlus).map_zero X.obj Y.obj

/-- The middle support and orthogonality conditions are imposed at every positive precision. -/
@[expose] def originalOrderMiddleLevels : ObjectProperty (D) :=
  fun X ↦ ∀ n, finiteMiddleSupport k m (A n) (X.level n)

instance : (originalOrderMiddleLevels k m ι ψ).IsClosedUnderIsomorphisms where
  of_iso e h n := (finiteMiddleSupport k m (A n)).prop_of_iso ((CoefficientSystem.evaluation n).mapIso e) (h n)

/-- Uniformly bounded systems with universal reductions and levelwise middle support. -/
abbrev originalOrderMiddleSystems : ObjectProperty (D) :=
  boundedUniversalOrderSystems k m ι ψ ⊓ originalOrderMiddleLevels k m ι ψ

include odd nt in
/-- The system transform preserves and reflects the middle conditions at all levels. -/
theorem originalOrderSystem_middleLevels_iff (X : (D)) :
    originalOrderMiddleLevels k m ι ψ ((G).obj X) ↔ originalOrderMiddleLevels k m ι ψ X := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  let c := Katz.finiteCharacterResidue ι ψ
  let jl : CompactificationOf (Over.mk (affineLineStructureMap k)) := IsCofiltered.nonempty.some
  apply forall_congr'
  intro n
  let h := originalOrderCharacter_sum c odd nt n
  let u := originalOrder_cardUnit c odd n
  exact and_congr (vectorUpperCondition_transform_iff k m _ _ B (fourierOriginLift k) j jl h u (X.level n) 0)
    (vectorLowerOrthogonal_transform_iff k m _ _ B (fourierOriginLift k) j jl h u (X.level n) 0)

/-- The system equivalence restricts to the full subcategory with all three conditions. -/
@[expose] def originalOrderMiddleSystemEquivalence :
    (originalOrderMiddleSystems k m ι ψ).FullSubcategory ≌ (originalOrderMiddleSystems k m ι ψ).FullSubcategory := by
  have := originalOrderSystemTransform_isEquivalence k m B ι ψ j odd nt
  have (n : ℕ) := originalOrderVectorTransform_isEquivalence k m B j ι ψ odd nt n
  apply (G).asEquivalence.congrFullSubcategory
  funext X
  exact propext (and_congr (and_congr (originalOrderSystem_uniformBounded_iff k m B ι ψ j odd nt X)
    (CoefficientSystem.transform_universal_iff _ _ _ X)) (originalOrderSystem_middleLevels_iff k m B ι ψ j odd nt X))

/-- Categorical simplicity in the system subcategory is preserved and reflected. -/
theorem originalOrderMiddleSystem_simple_iff (X : (originalOrderMiddleSystems k m ι ψ).FullSubcategory) :
    Simple ((originalOrderMiddleSystemEquivalence k m B ι ψ j odd nt).functor.obj X) ↔ Simple X :=
  simple_obj_iff _ X

end DimensionGrowth.Fourier
