/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionCoefficients
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedPlusRestriction
import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution

/-! Testing the canonical compact-support comparison on a bounded-below
input by the closed restriction computed in the ambient derived category. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The unrestricted calculation of the boundary implies invertibility of
the canonical bounded-below map from extension by zero to ordinary direct image. -/
theorem openComparison_of_unboundedBoundary (Λ : Type) [CommRing Λ] {X U Z : Scheme.{0}}
    (i : Z ⟶ X) (j : U ⟶ X) [IsOpenImmersion j] (cover : Set.range j.base = (Set.range i.base)ᶜ)
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ U))
    (zero : IsZero (((etaleModuleInverseImage.{0,0} Λ i).mapDerivedCategory).obj
      ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ j).obj M.obj))) :
    IsIso ((etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ j).app M) := by
  apply (openComparison_iff_boundary Λ i j cover M).2
  rw [IsZero.iff_id_eq_zero]
  apply DerivedCategory.Plus.ι.map_injective
  let e := Functor.boundedDerivedIso (etaleModuleDirectImage.{0,0} Λ j)
    (etaleModuleDerivedDirectImageUnbounded.{0,0} Λ j) (etaleModuleDerivedDirectImageUnboundedUnitH.{0,0} Λ j)
    (fun K => Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ K)
  have cmp := ((etaleModuleInverseImage.{0,0} Λ i).mapDerivedCategory).mapIso (e.app M)
  exact (zero.of_iso cmp).eq_of_src _ _

end DimensionGrowth.Fourier
