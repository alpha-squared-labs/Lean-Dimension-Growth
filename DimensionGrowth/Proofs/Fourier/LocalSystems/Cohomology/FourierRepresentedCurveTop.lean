/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FiniteTypeContinuousModuleCoinvariants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveRepresentationCoinvariantsBijective

/-! The second compact group of the represented module on a smooth
proper integral curve in the small coefficient universe. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
local instance representedTopEnoughInjectives (S : Type) [Ring S] (Y : Scheme.{0}) :
    EnoughInjectives (EtaleModules.{0,0} S Y) := etaleModules_enoughInjectives.{0,0} S Y

/-- Stacks 03VK identifies the second derived sections of the extension
by zero with the coinvariants of its original monodromy module. -/
@[no_expose] def representedCompactTwoCoinvariants
    {K : Type} [Field K] [IsAlgClosed K] {C : Scheme.{0}} (q : C ⟶ Spec (.of K))
    [IsIntegral C] [IsProper q] [Smooth q] (dim : topologicalKrullDim C = 1)
    (S : Type) [Ring S] [Fintype S] (B : BigEtaleSite.{0}) (U : B.Scheme) [ConnectedSpace U.obj]
    (y : GeometricPoint U.obj) (hn : IsUnit ((Fintype.card S : ℕ) : K)) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (Fintype.card S)) (j : U.obj ⟶ C) [IsOpenImmersion j]
    (hfin : ((Set.range j.base)ᶜ).Finite)
    (N : FiniteTypeContinuousModule.{0,1,1} S (EtaleFundamentalGroup U.obj y)) :
    (((etaleModuleGlobalSections.{0,0} S C).rightDerivedPlus ((2 : ℕ) : ℤ)).obj
      ((etaleModuleExtensionByZero.{0,0} S j).obj ((representationSheaf B U y S).obj N))) ≃ₗ[S]
        Stacks.Trace.coinvariants (finiteTypeContinuousModuleRepresentation S _ N) := by
  have : IsCurve K q := { topologicalKrullDim_eq_one := dim }
  exact LinearEquiv.ofBijective (curveRepresentationCoinvariantsMap B U y q S hn hζ j hfin N)
    (bijective_curveRepresentationCoinvariantsMap q S B U y hn hζ j hfin N)

end DimensionGrowth.Fourier
