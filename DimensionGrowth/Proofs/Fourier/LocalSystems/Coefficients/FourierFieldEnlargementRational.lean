/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldEnlargementLattices
import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTowerAdjunction
import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionMiddleSupport

/-! The additive change of actual bounded universal lattices descends to
rational coefficients and preserves rational upper perverse support. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable (k : Type) [Field k] (m : ℕ) {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] (EF : E ≤ F)
local notation "A" K:arg n:arg => extensionIntegerLevel K n
local notation "P" K:arg n:arg => vectorBoundedConstructible k m (A K n)
local notation "lat" K:arg => extensionBoundedLattices k m K
local notation "Q" K:arg => (binaryDenominators (lat K).FullSubcategory).Q
local notation "L" => extensionFieldChangeLattices k m EF

/-- Coefficient change is additive on the actual compatible maps of a lattice. -/
instance extensionFieldChangeLattices_additive : (L).Additive where
  map_add {X Y f g} := by
    apply (lat F).ι.map_injective
    apply CoefficientSystem.Hom.ext
    funext n
    let ρ := extensionLevelInclusion EF n
    have flat : ρ.Flat := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1
    let V := Spec (.of (MvPolynomial (Fin m) k))
    let T := etaleModuleExtendScalars ρ V
    let adj := etaleModuleExtendScalarsAdj ρ V
    have : T.IsLeftAdjoint := adj.isLeftAdjoint
    have : T.Additive := adj.left_adjoint_additive
    have : PreservesFiniteLimits T := flatEtaleExtendScalars_preservesFiniteLimits ρ flat V
    apply (P F n).ι.map_injective
    exact T.mapDerivedCategoryPlus.map_add (f := (f.hom.app n).hom) (g := (g.hom.app n).hom)

/-- Forward change of the integer coefficient field after inverting two. -/
@[expose] def extensionFieldChangeRational : extensionRationalSystems k m E ⥤ extensionRationalSystems k m F :=
  (binaryLocalizer _ (L)).localizedFunctor (Q E) (Q F)
local notation "G" => extensionFieldChangeRational k m EF

/-- Rational scalar change is represented by scalar change of the chosen lattice. -/
def extensionFieldChangeRationalSquare : (Q E) ⋙ (G) ≅ (L) ⋙ (Q F) :=
  Localization.Lifting.iso _ (binaryDenominators (lat E).FullSubcategory) ((binaryLocalizer _ (L)).functor ⋙ _) ((binaryLocalizer _ (L)).localizedFunctor (Q E) (Q F))

/-- A representative satisfying an upper perverse support bound gives a
representative satisfying that same bound over every larger finite field. -/
theorem extensionFieldChangeRational_upper (Y : extensionRationalSystems k m E) (t : ℤ)
    (h : extensionRationalUpper k m E t Y) : extensionRationalUpper k m F t ((G).obj Y) := by
  obtain ⟨X,⟨e⟩⟩ := h
  exact ⟨⟨(L).obj X.obj,extensionFieldChangeLattices_upper k m EF X.obj t X.property⟩,
    ⟨((extensionFieldChangeRationalSquare k m EF).app X.obj).symm ≪≫ (G).mapIso e⟩⟩

end DimensionGrowth.Fourier
