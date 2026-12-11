/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionRationalSystems
import all DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFiniteSupportHeart

/-! Middle support on each object-dependent coefficient field. Its lower
condition tests all rational morphisms in the ambient category. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) (E : IntermediateField ℚ_[2] (PadicAlgCl 2))
    [FiniteDimensional ℚ_[2] E]
local notation "P" => extensionBoundedLattices k m E
local notation "Q" => (binaryDenominators (P).FullSubcategory).Q
local notation "D" => extensionRationalSystems k m E

/-- Each ordinary cohomology sheaf obeys the specified geometric support
bound, on every positive precision of the whole lattice. -/
abbrev extensionLatticeUpper (t : ℤ) : ObjectProperty (P).FullSubcategory :=
  fun X ↦ ∀ n : ℕ, vectorUpperCondition k m (extensionIntegerLevel E n) t (X.obj.level n)

/-- Rational upper support is witnessed by an integral lattice over this
coefficient field. The definition is independent of the Fourier character. -/
abbrev extensionRationalUpper (t : ℤ) : ObjectProperty (D) :=
  ((extensionLatticeUpper k m E t).ι ⋙ (Q)).essImage

local notation "U" t:arg => extensionRationalUpper k m E t
abbrev extensionRationalMiddle : ObjectProperty (D) := (U 0) ⊓ (U (-1)).rightOrthogonal
local notation "M" => extensionRationalMiddle k m E

variable [Fintype k] (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (inc : characterCoefficientField ι ψ ≤ E) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "T" => extensionLatticeFourierEquivalence k m E B ι ψ inc j odd nt
local notation "F" => extensionRationalFourierEquivalence k m E B ι ψ inc j odd nt

theorem extensionLatticeUpper_transform_iff (X : (P).FullSubcategory) (t : ℤ) :
    extensionLatticeUpper k m E t ((T).functor.obj X) ↔ extensionLatticeUpper k m E t X := by
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  apply forall_congr'
  intro n
  exact vectorUpperCondition_transform_iff k m _ _ B (fourierOriginLift k) j IsCofiltered.nonempty.some
    (extensionIntegerCharacter_sum ι ψ E inc odd nt n) (extensionIntegerCardUnit ι ψ E inc odd n) (X.obj.level n) t

/-- Fourier preserves and reflects the geometric upper bounds in this
field's rational category. -/
theorem extensionRationalUpper_transform_iff (Y : (D)) (t : ℤ) : (U t) ((F).functor.obj Y) ↔ (U t) Y := by
  let c := extensionRationalFourierLatticeSquare k m E B ι ψ inc j odd nt
  let b := extensionLatticeUpper_transform_iff k m E B ι ψ inc j odd nt
  have iso {X Y : (P).FullSubcategory} (e : X ≅ Y) (h : extensionLatticeUpper k m E t X) :
      extensionLatticeUpper k m E t Y := fun n ↦
    (vectorUpperCondition k m (extensionIntegerLevel E n) t).prop_of_iso
      ((CoefficientSystem.evaluation n).mapIso ((P).ι.mapIso e)) (h n)
  constructor
  · rintro ⟨Z,⟨e⟩⟩
    let X := (T).functor.objPreimage Z.obj
    let v := (T).functor.objObjPreimageIso Z.obj
    exact ⟨⟨X,(b X t).mp (iso v.symm Z.property)⟩,
      ⟨(F).functor.preimageIso (c.app X ≪≫ (Q).mapIso v ≪≫ e)⟩⟩
  · rintro ⟨X,⟨e⟩⟩
    exact ⟨⟨(T).functor.obj X.obj,(b X.obj t).mpr X.property⟩,
      ⟨(c.app X.obj).symm ≪≫ (F).functor.mapIso e⟩⟩

theorem extensionRationalMiddle_transform_iff (Y : (D)) : (M) ((F).functor.obj Y) ↔ (M) Y :=
  and_congr (extensionRationalUpper_transform_iff k m E B ι ψ inc j odd nt Y 0)
    (rightOrthogonal_iff_of_equivalence (F).functor (U (-1))
      (fun X ↦ extensionRationalUpper_transform_iff k m E B ι ψ inc j odd nt X (-1)) Y)

/-- All normalized transforms act on the same full rational middle subcategory
over a field containing the corresponding characters. -/
@[expose] def extensionRationalMiddleFourier : (M).FullSubcategory ≌ (M).FullSubcategory := by
  apply (F).congrFullSubcategory
  funext Y
  exact propext (extensionRationalMiddle_transform_iff k m E B ι ψ inc j odd nt Y)

theorem extensionRationalMiddle_simple_iff (Y : (M).FullSubcategory) :
    Simple ((extensionRationalMiddleFourier k m E B ι ψ inc j odd nt).functor.obj Y) ↔ Simple Y :=
  simple_obj_iff _ Y

end DimensionGrowth.Fourier
