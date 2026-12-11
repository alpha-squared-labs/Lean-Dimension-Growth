/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactCohomologyNaturality
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityTorsionCoefficientDiagram
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ShriekConstantCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleCohomologyForget
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactScalarRestrictionAction

/-! The fixed-ring modules in `Claim.nonsplitOrthogonality`, with their original transition maps, in
the coordinates of derived compactly supported cohomology. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open Stacks.Frobenius
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (k : Type) [Field k] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k))
  (j : CompactificationOf (Over.mk f)) (n : ℕ)
local notation "Fbig" => EtaleModules.{0,0} R X
local notation "L" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)
local notation "Q" => compactlySupportedCohomologyGroup.{0,0} k f j R (n : ℤ)
local notation "T" => DerivedCategory.Plus.singleFunctor (Fbig) 0 ⋙ (Q)
local notation "A" => fourierCompactModuleFunctor j.immersion R n

private theorem derivedCompact_smul (F : Fbig) (r : R) (x : (T).obj F) :
    (T).map (r • 𝟙 F) x = r • x := by
  let e := compactDerivedSections R k f j n
  let E := etaleModuleExtensionByZero.{0,0} R j.immersion
  let G := etaleModuleGlobalSections.{0,0} R j.space
  have := Stacks.DerivedLinear.rightDerived_linear (R := R) G n
  have h := ConcreteCategory.congr_hom (e.hom.naturality (r • 𝟙 F)) x
  change e.hom.app F ((T).map (r • 𝟙 F) x) = (G.rightDerived n).map (E.map (r • 𝟙 F)) (e.hom.app F x) at h
  rw [etaleModuleExtensionByZero_map_smul_id, (G.rightDerived n).map_smul r (𝟙 (E.obj F)), (G.rightDerived n).map_id] at h
  apply (e.app F).toLinearEquiv.injective
  exact h.trans ((e.app F).toLinearEquiv.map_smul r x).symm

private theorem smallCompact_smul (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (r : R) (x : (A).obj F) :
    (A).map (r • 𝟙 F) x = r • x := by
  change (fourierModuleCohomologyFunctor _ R n).map ((extensionByZero j.immersion R).map (r • 𝟙 F)) x = _
  rw [extensionByZero_scalar]
  rfl

/-- Linear coordinates for the original coefficient action on the compact group. -/
@[no_expose] def compactLinearCoordinates (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (A).obj F ≃ₗ[R] (T).obj ((L).obj F) := by
  refine { compactDerivedCoordinates R k f j n F with map_smul' := ?_ }
  intro r x
  rw [← smallCompact_smul R k f j n F r x]
  have h := compactDerivedCoordinates_naturality R k f j n (r • 𝟙 F) x
  have hl : (L).map (r • 𝟙 F) = r • 𝟙 ((L).obj F) := by
    apply Sheaf.hom_ext
    ext V z
    rfl
  rw [hl] at h
  exact h.trans (derivedCompact_smul R k f j n _ r _)

/-- A single natural isomorphism identifies the lifted small compact module
and the derived compact module. In particular it applies to every reduction. -/
@[no_expose] def compactModuleComparison :
    (A) ⋙ ModuleCat.uliftFunctor.{1,0} R ≅ liftedSingle R X ⋙ (Q) :=
  NatIso.ofComponents (F := (A) ⋙ ModuleCat.uliftFunctor.{1,0} R) (G := liftedSingle R X ⋙ (Q))
    (fun F ↦ ((ULift.moduleEquiv (R := R) (M := (A).obj F)).trans (compactLinearCoordinates R k f j n F)).toModuleIso) (by
    intro F F' h
    ext x
    exact compactDerivedCoordinates_naturality R k f j n h x.down)

end DimensionGrowth.EndpointOrthogonality
