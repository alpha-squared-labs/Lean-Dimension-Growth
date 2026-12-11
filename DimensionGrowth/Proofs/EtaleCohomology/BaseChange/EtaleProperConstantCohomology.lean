/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDerivedComparison
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtProper
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

/-! Constant coefficients on a proper scheme over a field, in the two
cohomology models used by Katz specialization and Stacks 0GLH. -/
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology

namespace DimensionGrowth.EtaleSiteComparison

open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (j : CompactificationOf (Over.mk f)) {R : Type} [CommRing R] (M : ModuleCat.{0} R)
local notation "L" => ModuleCat.uliftFunctor.{1,0} R
local notation "J" => X.smallEtaleTopology

/-- For any chosen compactification of a proper scheme, ordinary cohomology
of the constant underlying group computes Stacks' derived compact cohomology
of the constant module, in every degree and for every coefficient module. -/
def properConstantCohomologyEquiv (q : ℕ) :
    Sheaf.H.{0} ((constantSheaf (J) AddCommGrpCat.{0}).obj
      ((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).obj M)) q ≃+
    ((compactlySupportedCohomologyGroup.{0,0} k f j R (q : ℤ)).obj
      ((DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X) 0).obj
        ((constantSheaf (J) (ModuleCat.{1} R)).obj ((L).obj M)))) := by
  let F := (constantSheaf (J) (ModuleCat.{0} R)).obj M
  let A := Sheaf.functorH.{0} (J) q
  let H := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X) 0 ⋙
    compactlySupportedCohomologyGroup.{0,0} k f j R (q : ℤ)
  have := smallEtaleModuleLiftPreservesSheafification R X
  let lift := (constantCommuteCompose (J) (L)).app M
  exact (A.mapIso (constantUnderlyingAbelian (X := X) M)).symm.addCommGroupIsoToAddEquiv.trans
    ((fourierCompactCohomologyOfProper j F q).symm.trans
      ((compactCohomologyDerivedEquiv R k f j F q).trans (H.mapIso lift).toLinearEquiv.toAddEquiv))

/-- Finiteness of Stacks compact cohomology on constructible coefficients
implies finiteness of ordinary constant cohomology on this proper scheme.
The constant sheaf is constructible because its coefficient module is finite. -/
theorem finite_properConstant_of_compactFiniteness [Finite R] [IsNoetherianRing R]
    [Module.Finite R M] (q : ℕ) (B : BigEtaleSite.{0}) (hX : B.Contains X)
    (finite : ∀ F : EtaleModules.{0,0} R X, IsBigSiteConstructibleEtaleModule B (B.obj X hX) R F →
      Module.Finite R ((compactlySupportedCohomologyGroup.{0,0} k f j R (q : ℤ)).obj
        ((DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X) 0).obj F))) :
    Finite (Sheaf.H.{0} ((constantSheaf (J) AddCommGrpCat.{0}).obj
      ((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).obj M)) q) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let N := (L).obj M
  let F := (constantSheaf (J) (ModuleCat.{1} R)).obj N
  have hN : Module.Finite R N := Module.Finite.equiv (ULift.moduleEquiv (R := R) (M := M)).symm
  have hF := isConstructibleEtaleModule_constantSheaf_of_finite B (B.obj X hX) R N hN
  have := finite F hF
  let D := (compactlySupportedCohomologyGroup.{0,0} k f j R (q : ℤ)).obj
    ((DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X) 0).obj F)
  have : Finite D := Module.finite_of_finite R
  exact Finite.of_equiv D (properConstantCohomologyEquiv f j M q).toEquiv.symm

end DimensionGrowth.EtaleSiteComparison
