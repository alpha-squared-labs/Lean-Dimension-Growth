/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseThreeDerivedFinite
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierDerivedSerreWindow

/-! Constructibility of the low cohomology of a derived direct image from
the ordinary higher direct images along the relevant diagonals. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier

attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ] [Finite Λ] {W X : Scheme.{0}} [IsNoetherian X]
local notation "A" => EtaleModules.{0,0} Λ W
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A) i
local notation "HX" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ X) i
local notation "D" j:arg => etaleModuleDirectImage.{0,0} Λ j
local notation "Con" => IsConstructibleEtaleModule (X := X) Λ

/-- Filter the source by its ordinary cohomology. To get constructibility
in degree i it suffices to test R^q j_* H^b for q+b=i. -/
theorem window_directImage_cohomology_constructible (j : W ⟶ X)
    (a b i : ℤ) (M : DerivedCategory.Plus (A)) (ge : M.IsGE a) (le : M.IsLE b)
    (finite : ∀ h : ℤ, a ≤ h → h ≤ b → ∀ q : ℕ, (q:ℤ)+h = i →
      (Con) (((D j).rightDerived q).obj ((H h).obj M))) :
    (Con) ((HX i).obj ((D j).rightDerivedFunctorPlus.obj M)) := by
  have : (Con).IsSerreClass := constructibleSerre Λ X
  exact window_rightDerived_serre (D j) (Con) a b i M ge le finite

end DimensionGrowth.Fourier
