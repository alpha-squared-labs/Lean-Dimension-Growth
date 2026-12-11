/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierFaithfulScalarExtension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientHeartExtension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldEnlargementRational
import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalMorphisms

/-! Descent of morphism equalities and rational perverse lower bounds
along an actual finite extension of the coefficient field. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ)
    {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]
    (EF : E ≤ F)
local notation "P" K:arg => extensionBoundedLattices k m K
local notation "Q" K:arg => (binaryDenominators (P K).FullSubcategory).Q
local notation "G" => extensionFieldChangeLattices k m EF
local notation "H" => extensionFieldChangeRational k m EF

/-- All morphisms of the original integral tower can be tested after
enlarging the coefficient field, independently of ramification. -/
instance extensionFieldChangeLattices_faithful : (G).Faithful := by
  constructor
  intro X Y f g h
  apply (P E).ι.map_injective
  apply CoefficientSystem.Hom.ext
  funext n
  let ρ := extensionLevelInclusion EF n
  let := ρ.toAlgebra
  obtain ⟨d,⟨i⟩,⟨b⟩⟩ := extensionLevelInclusion_positiveBasis EF n
  let flat := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1
  let L := boundedConstructibleFlatExtend ρ flat k m
  have : L.Faithful := boundedConstructibleFreeExtend_faithful b flat k m i
  exact L.map_injective (congrArg (fun v : (G).obj X ⟶ (G).obj Y ↦ v.hom.app n) h)

private def rationalFunctorComparison : binaryRationalFunctor (G) ≅ (H) := by
  let W := binaryDenominators (P E).FullSubcategory
  let J := (G) ⋙ (Q F)
  letI : Localization.Lifting (Q E) W J (binaryRationalFunctor (G)) := ⟨binaryRationalComparison (G)⟩
  letI : Localization.Lifting (Q E) W J (H) := ⟨extensionFieldChangeRationalSquare k m EF⟩
  exact Localization.liftNatIso (Q E) W J J _ _ (Iso.refl _)

/-- Binary localization preserves the faithfulness of scalar extension
on whole lattices. This tests equality of arbitrary rational morphisms. -/
instance extensionFieldChangeRational_faithful : (H).Faithful :=
  Functor.Faithful.of_iso (rationalFunctorComparison k m EF)

instance extensionFieldChangeRational_additive : (H).Additive :=
  Functor.additive_of_iso (rationalFunctorComparison k m EF)

/-- If the enlarged object is right orthogonal to every upper object
over F then the original is right orthogonal to every upper object over E.
The test applies to any rational object and every perverse degree. -/
theorem extensionFieldChangeRational_descendLower (Y : extensionRationalSystems k m E) (b : ℤ)
    (low : (extensionRationalUpper k m F b).rightOrthogonal ((H).obj Y)) :
    (extensionRationalUpper k m E b).rightOrthogonal Y := by
  intro X f upper
  apply (H).map_injective
  rw [(H).map_zero]
  exact low ((H).map f) (extensionFieldChangeRational_upper k m EF X b upper)

end DimensionGrowth.Fourier
