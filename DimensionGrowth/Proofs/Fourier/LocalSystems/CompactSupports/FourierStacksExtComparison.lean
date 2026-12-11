/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtCoefficients
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseTopDegreeComparison
public import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.Compactifications

/-! The geometric input for the Fourier support theorem in the module Ext
groups of Stacks' compactification. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
namespace DimensionGrowth
open Stacks.Cohomology.GlobalSections

variable {V Y : Scheme.{0}} (j : V ⟶ Y) [IsOpenImmersion j] (R : Type) [CommRing R]

local instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology (ModuleCat.{1} R)) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology (ModuleCat.{1} R)
  have := Stacks.EtaleCohomology.etaleModules_enoughInjectives.{0,0} R S
  exact hasExt_of_enoughInjectives.{1} _

/-- The module Ext group of the extension by zero of the constant sheaf on
the open subscheme, with the same two arguments as in Stacks. -/
abbrev fourierStacksConstantCompactExt (d : ℕ) :=
  Ext.{1} (constantModuleSheaf R Y.smallEtaleTopology)
    ((Stacks.EtaleCohomology.etaleModuleExtensionByZero.{0,0} R j).obj
      (constantModuleSheaf R V.smallEtaleTopology)) d

/-- The underlying abelian cohomology used in compact Shapiro agrees with the
module Ext group. No restriction on the characteristic or degree is needed. -/
def fourierStacksConstantCompactExtEquiv (d : ℕ) :
    fourierStacksConstantCompact j R d ≃+ fourierStacksConstantCompactExt j R d :=
  (((fourierStacksUnderlyingExtIso Y R d).app
    ((Stacks.EtaleCohomology.etaleModuleExtensionByZero.{0,0} R j).obj
      (constantModuleSheaf R V.smallEtaleTopology))).symm).addCommGroupIsoToAddEquiv

/-- The top-degree calculation on a smooth irreducible cover, expressed in
Ext of sheaves of modules over the actual finite coefficient ring. -/
def FourierStacksExtTopDegree (K : Type) [Field K] (e : ℕ) : Prop :=
  ∀ (Z : Scheme.{0}) (p : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension e p]
    [TopologicalSpace.NoetherianSpace Z] [IrreducibleSpace Z] (M : CompactificationOf (Over.mk p)) (n : ℕ),
    Nonempty (fourierStacksConstantCompactExt M.immersion (ZMod (2^n)) (2*e) ≃+ ZMod (2^n))

/-- The geometric input for the leading Fourier group is precisely the
corresponding finite-coefficient calculation in module Ext. -/
theorem fourierStacksTopDegree_iff_ext (K : Type) [Field K] (e : ℕ) :
    FourierStacksTopDegree K e ↔ FourierStacksExtTopDegree K e := by
  constructor
  · intro degree Z p _ _ _ M n
    let M' : TauCeti.Compactification p :=
      TauCeti.Compactification.ofHom M.immersion M.toBase M.obj.hom.w
    exact (degree Z p M' n).map fun eqv ↦ (fourierStacksConstantCompactExtEquiv M.immersion _ _).symm.trans eqv
  · intro degree Z p _ _ _ M n
    let f : Over.mk p ⟶ Over.mk M.p := Over.homMk M.j M.obj.ι_π
    let M' : CompactificationOf (Over.mk p) :=
      ⟨StructuredArrow.mk f, inferInstanceAs (IsOpenImmersion M.j), inferInstanceAs (IsProper M.p)⟩
    exact (degree Z p M' n).map fun eqv ↦ (fourierStacksConstantCompactExtEquiv M.j _ _).trans eqv

end DimensionGrowth
