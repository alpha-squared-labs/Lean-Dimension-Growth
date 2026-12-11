/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierSharedCharacterOrder
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalSupportBounds
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedOrderSystems

/-! The ambient rational category and its geometric support predicates depend only on the
coefficient order. Transport along equality of subalgebras identifies the whole tower,
including its transition maps. The Fourier kernel may still depend on the character. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A coefficient order whose positive binary quotients are all finite. -/
abbrev FiniteBinaryOrder := {S : Subalgebra ℤ_[2] Coeff // ∀ n, Finite (binaryOrderLevel S n)}

namespace FiniteBinaryOrder
variable (k : Type) [Field k] (m : ℕ) (S : FiniteBinaryOrder)
instance levelFinite (n : ℕ) : Finite (binaryOrderLevel S.val n) := S.property n
local notation "A" n:arg => binaryOrderLevel S.val n

/-- Restriction of bounded constructible complexes along the actual quotient ring map. -/
abbrev restrict {s t : ℕ} (h : s ≤ t) :=
  boundedConstructibleRestrict (binaryOrderReduce S.val h) (Ideal.Quotient.factor_surjective _) k m

local notation "R" => fun n ↦ restrict k m S (Nat.le_succ n)

instance restrict_additive {s t : ℕ} (h : s ≤ t) : (restrict k m S h).Additive where
  map_add {X Y f g} := by
    apply (vectorBoundedConstructible k m (A t)).ι.map_injective
    exact ((etaleModuleRestrictScalars (binaryOrderReduce S.val h) _).mapDerivedCategoryPlus).map_add

/-- Integral systems with one pair of cohomological bounds and universal reduction at each step. -/
abbrev lattices : ObjectProperty (CoefficientSystem (R)) :=
  (fun X ↦ ∃ a b : ℤ, ∀ n, (X.level n).obj.IsGE a ∧ (X.level n).obj.IsLE b) ⊓
    CoefficientSystem.hasUniversalReductions (R)

local notation "P" => lattices k m S

/-- Invert multiplication by two on whole bounded systems. -/
abbrev rational := (binaryDenominators (P).FullSubcategory).Localization

/-- A rational object has the upper bound when it admits one compatible lattice meeting
the geometric upper support condition at every precision. -/
abbrev upper (t : ℤ) : ObjectProperty (rational k m S) :=
  let U : ObjectProperty (P).FullSubcategory := fun X ↦ ∀ n, vectorUpperCondition k m (A n) t (X.obj.level n)
  (U.ι ⋙ (binaryDenominators (P).FullSubcategory).Q).essImage

/-- The lower half uses the right orthogonal inside this rational category. -/
abbrev middle : ObjectProperty (rational k m S) := upper k m S 0 ⊓ (upper k m S (-1)).rightOrthogonal

instance rationalZeroMorphisms : HasZeroMorphisms (rational k m S) :=
  inferInstanceAs (HasZeroMorphisms ((binaryDenominators (P).FullSubcategory).Localization))

/-- Equality of embedded coefficient orders transports the category, including the
semilinear maps between levels. -/
def congr {S T : FiniteBinaryOrder} (h : S = T) : rational k m S ≌ rational k m T := by
  subst T
  exact CategoryTheory.Equivalence.refl

theorem congr_upper {S T : FiniteBinaryOrder} (h : S = T) (t : ℤ) (X : rational k m S) :
    upper k m T t ((congr k m h).functor.obj X) ↔ upper k m S t X := by subst T; rfl

theorem congr_middle {S T : FiniteBinaryOrder} (h : S = T) (X : rational k m S) :
    middle k m T ((congr k m h).functor.obj X) ↔ middle k m S X := by subst T; rfl
end FiniteBinaryOrder

variable (k : Type) [Field k] [Fintype k] (m : ℕ) (ι : Coeff →+* ℂ)

/-- The order for the entire category, defined without choosing a character. -/
abbrev commonBinaryOrder : FiniteBinaryOrder :=
  ⟨sharedCharacterOrder k ι, fun n ↦ sharedCharacterOrderLevel_finite _ n⟩

set_option maxHeartbeats 800000

variable {k} (ψ χ : AddChar k ℂ)

/-- The original character order with its finite levels. -/
abbrev originalBinaryOrder : FiniteBinaryOrder :=
  ⟨characterOrder ι ψ, fun n ↦ characterOrderLevel_finite ι ψ (n+1)⟩

/-- At the original embedded order, the ambient integral systems, transitions and localization agree by definition. -/
def originalRationalOrderIdentification :
    rationalBoundedOrderSystems k m ι ψ ≌ FiniteBinaryOrder.rational k m (originalBinaryOrder ι ψ) :=
  CategoryTheory.Equivalence.refl

/-- Equal embedded orders give an equivalence between the original rational system categories. -/
def rationalOrderEquivalenceOfEq (h : characterOrder ι ψ = characterOrder ι χ) :
    rationalBoundedOrderSystems k m ι ψ ≌ rationalBoundedOrderSystems k m ι χ :=
  (originalRationalOrderIdentification m ι ψ).trans
    ((FiniteBinaryOrder.congr k m (Subtype.ext h : originalBinaryOrder ι ψ = originalBinaryOrder ι χ)).trans
      (originalRationalOrderIdentification m ι χ).symm)

theorem rationalOrderEquivalenceOfEq_support (h : characterOrder ι ψ = characterOrder ι χ)
    (X : rationalBoundedOrderSystems k m ι ψ) :
    (∀ t, rationalOrderUpper k m ι χ t ((rationalOrderEquivalenceOfEq m ι ψ χ h).functor.obj X) ↔
      rationalOrderUpper k m ι ψ t X) ∧
    (rationalOrderSupportMiddle k m ι χ ((rationalOrderEquivalenceOfEq m ι ψ χ h).functor.obj X) ↔
      rationalOrderSupportMiddle k m ι ψ X) := by
  let e : originalBinaryOrder ι ψ = originalBinaryOrder ι χ := Subtype.ext h
  exact ⟨fun t ↦ FiniteBinaryOrder.congr_upper k m e t X, FiniteBinaryOrder.congr_middle k m e X⟩

/-- The original rational category for a nontrivial character identified with the single
category over the common embedded order. -/
def sharedRationalOrderEquivalence (hψ : ψ ≠ 1) :
    rationalBoundedOrderSystems k m ι ψ ≌ FiniteBinaryOrder.rational k m (commonBinaryOrder k ι) :=
  (originalRationalOrderIdentification m ι ψ).trans
    (FiniteBinaryOrder.congr k m (Subtype.ext (sharedCharacterOrder_eq ι ψ hψ).symm :
      originalBinaryOrder ι ψ = commonBinaryOrder k ι))

theorem sharedRationalOrderEquivalence_support (hψ : ψ ≠ 1) (X : rationalBoundedOrderSystems k m ι ψ) :
    (∀ t, FiniteBinaryOrder.upper k m (commonBinaryOrder k ι) t ((sharedRationalOrderEquivalence m ι ψ hψ).functor.obj X) ↔
      rationalOrderUpper k m ι ψ t X) ∧
    (FiniteBinaryOrder.middle k m (commonBinaryOrder k ι) ((sharedRationalOrderEquivalence m ι ψ hψ).functor.obj X) ↔
      rationalOrderSupportMiddle k m ι ψ X) := by
  let e : originalBinaryOrder ι ψ = commonBinaryOrder k ι := Subtype.ext (sharedCharacterOrder_eq ι ψ hψ).symm
  exact ⟨fun t ↦ FiniteBinaryOrder.congr_upper k m e t X, FiniteBinaryOrder.congr_middle k m e X⟩

/-- The support-middle full subcategory over the common order. -/
def sharedRationalMiddleEquivalence (hψ : ψ ≠ 1) :
    (rationalOrderSupportMiddle k m ι ψ).FullSubcategory ≌
      (FiniteBinaryOrder.middle k m (commonBinaryOrder k ι)).FullSubcategory := by
  apply (sharedRationalOrderEquivalence m ι ψ hψ).congrFullSubcategory
  funext X
  exact propext (sharedRationalOrderEquivalence_support m ι ψ hψ X).2

theorem sharedRationalMiddle_simple_iff (hψ : ψ ≠ 1)
    (X : (rationalOrderSupportMiddle k m ι ψ).FullSubcategory) :
    Simple ((sharedRationalMiddleEquivalence m ι ψ hψ).functor.obj X) ↔ Simple X :=
  simple_obj_iff _ X

/-- Direct comparison for any two original nontrivial characters. -/
abbrev rationalOrderEquivalenceOfNontrivial (hψ : ψ ≠ 1) (hχ : χ ≠ 1) :
    rationalBoundedOrderSystems k m ι ψ ≌ rationalBoundedOrderSystems k m ι χ :=
  rationalOrderEquivalenceOfEq m ι ψ χ (characterOrder_eq_of_nontrivial ι ψ χ hψ hχ)

end DimensionGrowth.Fourier
