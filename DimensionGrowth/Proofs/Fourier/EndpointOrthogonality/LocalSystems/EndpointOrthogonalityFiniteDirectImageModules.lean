/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageDeck
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedSupportImage
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagram

/-! The finite direct-image comparison on ordinary small étale cohomology
is linear over the original coefficient ring and natural in that module. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (i : U ⟶ X) [IsFinite i] (R : Type) [CommRing R] (d : ℕ)
local notation "H" T:arg => fourierModuleCohomologyFunctor T R d
local notation "pf" => push i R
local notation "liftN" => finite_coverLiftNeighborhoods i

private def finiteImageModule (F : EtaleLinearHom.ModSheaf U R) :
    ((pf) ⋙ H X).obj F ≃ₗ[R] (H U).obj F where
  __ := finiteDirectImageCohomology i (liftN) (underlyingAbelian F) d
  map_smul' r x := finiteDirectImageCohomology_naturality i (liftN) (coefficientEnd F r).asHom d x

/-- The natural isomorphism can be applied to arbitrary diagrams of
coefficients, with no flatness or finite-generation assumption. -/
@[no_expose] def finiteImageModuleCohomology : (pf) ⋙ H X ≅ H U :=
  NatIso.ofComponents (fun F ↦ (finiteImageModule i R d F).toModuleIso) (by
    intro F G m
    apply ModuleCat.hom_ext
    ext x
    exact finiteDirectImageCohomology_naturality i (liftN)
      ((sheafCompose U.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).map m) d x)

end DimensionGrowth.EndpointOrthogonality
