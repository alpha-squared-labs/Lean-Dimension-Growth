/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityModuleUniverseLift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitFreeSpaceSpecialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldSheaves

/-! Absolute compact modules over a separably closed field as the actual
geometric stalks of the compact higher image, naturally in the coefficient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleSiteComparison EtaleBaseChange EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] {X : Scheme.{0}} {p : X ⟶ Spec (.of Ω)}
  (C : TauCeti.Compactification p) (R : Type) [CommRing R] (n : ℕ)
local notation "B" => Spec (.of Ω)
local notation "L" => ModuleCat.uliftFunctor.{1,0} R
local notation "Lift" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (L)
local notation "Γ" S:arg => etaleModuleGlobalSections.{0,0} R S
local notation "Φ" => (Scheme.pointSmallEtale (𝟙 (B))).sheafFiber (A := ModuleCat.{0} R)
local instance compactPointSmallLimits : HasLimitsOfSize.{0,0} (ModuleCat.{1} R) := hasLimitsOfSizeOfUnivLE _
local instance compactPointBigLimits : HasLimitsOfSize.{1,1} (ModuleCat.{1} R) := ModuleCat.hasLimitsOfSize.{1,1,1,0}

local instance compactPointInjectives (S : Scheme.{0}) : EnoughInjectives (EtaleModules.{0,0} R S) := etaleModules_enoughInjectives.{0,0} R S

/-- The small compact group on this compactification is the stalk of its
compact higher image at the canonical geometric point. -/
@[no_expose] def compactModulePoint :
    fourierCompactModuleFunctor C.j R n ≅ chartCompactHigherImage C R n ⋙ (Φ) := by
  let P := Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R C.p
  let U := extensionByZero C.j R
  let A := chartCompactHigherImage C R n
  have : (Γ (B)).IsEquivalence := isEquivalence_globalSections_of_isSepClosed Ω (ModuleCat.{1} R)
  have terminal : IsTerminal (baseObject (B)) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  let a := compactModuleComparison R Ω p (stacksCompactification C) n
  let b := Functor.isoWhiskerLeft (Lift X) (compactDerivedSections R Ω p (stacksCompactification C) n)
  let c := Functor.isoWhiskerRight (coefficientLiftStacksModuleExtensionByZero C.j R) ((Γ C.Xbar).rightDerived n)
  let d := Functor.isoWhiskerLeft (U ⋙ (Lift C.Xbar))
    (exactPostcomp P (Γ (B)) (Γ C.Xbar) (etaleModuleGlobalSectionsDirectImageIso.{0,0} C.p R) n).symm
  let e := Functor.isoWhiskerLeft U (Functor.isoWhiskerRight (moduleHigherCoefficientLift R C.p n).symm (Γ (B)))
  let g := Functor.isoWhiskerLeft (A ⋙ (Lift (B))) (Sheaf.ΓNatIsoSheafSections (B).smallEtaleTopology (ModuleCat.{1} R) terminal)
  let h := Functor.isoWhiskerLeft A (Functor.isoWhiskerRight (geometricPointSections (R := R) (Ω := Ω)).symm (L))
  apply Functor.fullyFaithfulCancelRight (L)
  exact a ≪≫ b ≪≫ c ≪≫ d ≪≫ e ≪≫ g ≪≫ h

open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients in
/-- A fixed additive group action on each finite higher image kills the
actual absolute compact module after its inverse limit and any prescribed
nontrivial character specialization. -/
theorem regularPhase_absoluteSpecialization {k A : Type} [Field k] [Fintype k]
    [CommRing A] [Nontrivial A] [Algebra k A] (t : A) {v : Spec (.of A) ⟶ (B)}
    (V : TauCeti.Compactification v) (h : RegularPhaseFixed (k := k) t V) (d : ℕ)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierIntegralLevelDiagram (k := k) t ⋙ fourierCompactModuleFunctor V.j (Integral k) d))) := by
  let P := Scheme.pointSmallEtale (𝟙 (B))
  let := moduleSheafFibreLinear (Integral k) P
  have zero := RegularPhaseFixed.specializes (k := k) t V h d (P.sheafFiber (A := ModuleCat.{0} (Integral k))) ι ψ nt
  let e := Functor.isoWhiskerLeft (fourierIntegralLevelDiagram (k := k) t) (compactModulePoint V (Integral k) d)
  exact zero.of_iso ((ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e))

end DimensionGrowth.EndpointOrthogonality
