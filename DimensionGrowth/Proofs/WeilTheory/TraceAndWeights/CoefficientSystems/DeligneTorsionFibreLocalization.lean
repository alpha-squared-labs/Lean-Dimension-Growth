/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneLocalizationTowerTriangle
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicStalkFiniteness
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactDerivedConcentration

/-! Proper base change for the integral finite-precision groups of an open
localization. The comparison uses the inverse-image open of the geometric
fibre and the actual quotient by the open part. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EtaleBaseChange EtaleCompactSections EtaleLinearHom EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] (O : X.Opens)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
  {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (N : ℕ) (pos : 0<N) (ann : N • 𝟙 F = 0)
local notation "P" => Scheme.pointSmallEtale s
local notation "M" => ModuleCat.{0} R
local notation "p" => pullback.fst f s
local notation "pb" => arithmeticPullback (p) (M)
local notation "V" => (p) ⁻¹ᵁ O

include pos ann in
def properTorsionStalkCohomology (d : ℕ) :
    ((P).sheafFiber.obj ((relativeDegree f R d).obj F) : M) ≃+ moduleCohomology ((pb).obj F) d := by
  let a := (P).sheafFiber.mapIso (boundedRightDerivedIso (push f R) F d)
  let b := stalkToFibre f F s d
  have : IsIso b := stalkToFibre_isIso_of_stacks095T f s (Marmon.proper_torsionBaseChange f) F N pos ann d
  let e := (forget₂ (M) AddCommGrpCat.{0}).mapIso (a ≪≫ asIso b) ≪≫ geometricModuleDerivedSections ((pb).obj F) d
  exact e.addCommGroupIsoToAddEquiv

include pos ann in
def properTorsionOpenStalkCohomology (d : ℕ) :
    ((P).sheafFiber.obj ((relativeDegree f R d).obj (openLocalization O.ι F).X₁) : M) ≃+
      moduleCohomology (openLocalization (V).ι ((pb).obj F)).X₁ d := by
  let L := etaleModuleOpenRestriction O.ι R ⋙ extensionByZero O.ι R
  have : (extensionByZero O.ι R).Additive := (extensionByZeroAdjunction O.ι).left_adjoint_additive
  let a := properTorsionStalkCohomology f s (L.obj F) N pos (coefficientAnnihilator_map L ann) d
  let b := (fourierModuleCohomologyFunctor _ R d).mapIso ((openPartBaseChange (p) O R).app F)
  exact a.trans b.toLinearEquiv.toAddEquiv

include pos ann in
def properTorsionClosedStalkCohomology (d : ℕ) :
    ((P).sheafFiber.obj ((relativeDegree f R d).obj (openLocalization O.ι F).X₃) : M) ≃+
      moduleCohomology (openLocalization (V).ι ((pb).obj F)).X₃ d := by
  let L := constructibleBoundaryFunctor (R:=R) O
  let a := properTorsionStalkCohomology f s (L.obj F) N pos (coefficientAnnihilator_map L ann) d
  let b := (fourierModuleCohomologyFunctor _ R d).mapIso ((boundaryPartBaseChange (p) O R).app F)
  exact a.trans b.toLinearEquiv.toAddEquiv

end DimensionGrowth.Deligne
