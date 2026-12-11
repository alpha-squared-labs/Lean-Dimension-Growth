/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseTriangles
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.WeakSerre.FiniteTypeLocallyConstant

/-! Ordinary finite-amplitude dévissage for locally constant relative compact
cohomology. The target uses only the weak Serre property of local systems. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] {U S : Scheme.{0}}
local notation "A" X:arg => EtaleModules.{0,0} Λ X
local notation "C" X:arg => DerivedCategory.Plus (A X)
local notation "H" X:arg n:arg => DerivedCategory.Plus.homologyFunctor (A X) n
local notation "loc" => IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology

/-- For a triangulated functor on bounded-below complexes, it suffices in a
finite window to test all compact cohomology sheaves of the ordinary layers.
Morphisms between layers and their extension classes are unrestricted. -/
theorem compactLisse_of_single_homologies (F : (C U) ⥤ (C S)) [F.CommShift ℤ] [F.IsTriangulated]
    (K : C U) (a : ℤ) (n : ℕ) (lo : K.IsGE a) (hi : K.IsLE (a + (n:ℤ)))
    (on : ∀ q : ℤ, a ≤ q → q ≤ a + (n:ℤ) → ∀ i : ℤ, loc ((H S i).obj
      (F.obj ((DerivedCategory.Plus.singleFunctor (A U) 0).obj ((H U q).obj K)))) ) :
    ∀ i : ℤ, loc ((H S i).obj (F.obj K)) := by
  let L : ObjectProperty (A S) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology Λ
  have : L.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf _ _
  let W := DerivedCategoryB.derivedCategoryB L
  have : W.IsTriangulated := DerivedCategoryB.derivedCategoryB_isTriangulated L (WeakSerre.isWeakSerre_of_isWeakSerreClass L)
  have : W.IsClosedUnderIsomorphisms := DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms L
    (WeakSerre.isWeakSerre_of_isWeakSerreClass L)
  let P := W.inverseImage (F ⋙ DerivedCategory.Plus.ι)
  exact DerivedCategory.Plus.prop_of_isGE_of_isLE P a n K lo hi on

end DimensionGrowth.Fourier
