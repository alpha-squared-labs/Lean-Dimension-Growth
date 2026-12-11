/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
public import StacksFrontier.AlgebraicGeometry.Properties.Unibranch
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafHom
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Abelian.RightDerived
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModulesCurves.LocallyConstantCoefficients.UnibranchExtensionByZero

/-! Finite compact cohomology with residual coefficients on a proper
curve, including extensions by zero from its unibranch opens. -/

public section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier

local instance (Y : Scheme.{0}) (S : Type) [Ring S] (W : Y.Etale) :
    HasWeakSheafify (Y.smallEtaleTopology.over W) (ModuleCat.{1} S) := by
  let := Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} Y.smallEtaleTopology S W
  infer_instance

local instance (Y : Scheme.{0}) (S : Type) [Ring S] : EnoughInjectives (EtaleModules.{0,0} S Y) :=
  etaleModules_enoughInjectives.{0,0} S Y

/-- Stacks 0GJH for a lisse sheaf over a finite binary field on an
irreducible geometrically unibranch open of a proper curve. -/
theorem finite_cohomology_of_unibranchOpen {K S : Type} [Field K] [IsAlgClosed K]
    [Field S] [Finite S] [CharP S 2] {Y U : Scheme.{0}}
    (q : Y ⟶ Spec (.of K)) [IsProper q] (dim : topologicalKrullDim Y ≤ 1)
    (j : U ⟶ Y) [IsOpenImmersion j] [IrreducibleSpace U] (hU : IsGeometricallyUnibranch U)
    (G : EtaleModules.{0,0} S U)
    (lisse : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant S U.smallEtaleTopology G) (i : ℕ) :
    Finite (((etaleModuleGlobalSections.{0,0} S Y).rightDerived i).obj
      ((etaleModuleExtensionByZero.{0,0} S j).obj G)) := by
  have ann : 2^1 • 𝟙 G = 0 := by
    ext T x
    change (2^1 : ℕ) • x = 0
    rw [← Nat.cast_smul_eq_nsmul S, Nat.cast_pow, CharP.cast_eq_zero S 2,
      zero_pow (by decide), zero_smul]
  have := TorsionModules.module_finite_cohomology_extensionByZero_of_isGeometricallyUnibranch
    S q dim j hU G lisse Nat.prime_two (by decide : 0 < 1) ann (.inr inferInstance) i
  exact Module.finite_of_finite S

end DimensionGrowth.Fourier
