/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksCharacterExcision
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyTransition

/-! Restriction of coefficients on the canonical compact Frobenius is
natural in the sheaf. Thus both the deck action and all dyadic
transition maps survive the same comparison. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {Λ Λ' k Ω : Type} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ') [Field k] [Fintype k]
    [Field Ω] [Algebra k Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (J : CompactificationOf (Over.mk f)) (i : ℤ)
local notation "res" => ModuleCat.restrictScalars.{1} ρ
local notation "rSh" => etaleModuleRestrictScalars ρ X
local notation "rC" => (rSh).mapCochainComplexPlus
local notation "C" R:arg => compactSupportFrobeniusFunctor.{0,0} R f J Ω ⋙ DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) i
local notation "H" R:arg => compactSupportSheafCohomology R f J Ω i
local notation "single" R:arg => sheafSingleComplex (X := X) R

def compactCoefficientComplexIso : (C Λ') ⋙ (res) ≅ (rC) ⋙ (C Λ) :=
  NatIso.ofComponents (fun V ↦ compactSupportFrobeniusCohomologyGroupRestrictScalarsIso ρ f J Ω V i)
    (fun e ↦ compactSupportFrobeniusCohomologyGroupRestrictScalarsIso_naturality ρ f J Ω e i)

def coefficientSingleIso : (single Λ') ⋙ (rC) ≅ (rSh) ⋙ (single Λ) :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex
    (rSh) (ComplexShape.up ℤ) 0).app V)) (by
    intro V W e
    apply ObjectProperty.hom_ext
    exact (HomologicalComplex.singleMapHomologicalComplex (rSh) (ComplexShape.up ℤ) 0).hom.naturality e)

def compactCoefficientSheafIso : (H Λ') ⋙ (res) ≅ (rSh) ⋙ (H Λ) :=
  Functor.isoWhiskerLeft (single Λ') (compactCoefficientComplexIso (Ω := Ω) ρ f J i) ≪≫
    Functor.isoWhiskerRight (coefficientSingleIso (X := X) ρ) (C Λ)

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p^q)
local notation "Fr" R:arg => compactSupportSheafFrobenius R f J Ω p q hcard i
local notation "E" => compactCoefficientSheafIso (Ω := Ω) ρ f J i

theorem compactCoefficientSheafIso_frobenius :
    Functor.whiskerRight (Fr Λ') (res) ≫ (E).hom = (E).hom ≫ Functor.whiskerLeft (rSh) (Fr Λ) := by
  apply NatTrans.ext
  funext V
  let G := (single Λ').obj V
  let e := (coefficientSingleIso (X := X) ρ).app V
  let F := Functor.whiskerRight (canonicalCompactSupportFrobeniusNatTrans.{0,0} Λ f J Ω p q hcard)
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} Λ) i)
  have h := restrictScalars_canonicalCompactSupportFrobeniusGroup ρ f J Ω p q hcard G i
  have h' := (F.naturality e.hom).symm
  change _ ≫ (compactSupportFrobeniusCohomologyGroupRestrictScalarsIso ρ f J Ω G i).hom ≫ (C Λ).map e.hom =
    ((compactSupportFrobeniusCohomologyGroupRestrictScalarsIso ρ f J Ω G i).hom ≫ (C Λ).map e.hom) ≫ _
  let v := (compactSupportFrobeniusCohomologyGroupRestrictScalarsIso ρ f J Ω G i).hom
  let w := (C Λ).map e.hom
  calc
    _ = (v ≫ F.app ((rC).obj G)) ≫ w := (Category.assoc _ v w).symm.trans (congrArg (· ≫ w) h)
    _ = v ≫ w ≫ F.app _ := (Category.assoc _ _ _).trans (congrArg (v ≫ ·) h')
    _ = _ := (Category.assoc _ _ _).symm

end DimensionGrowth.Deligne
