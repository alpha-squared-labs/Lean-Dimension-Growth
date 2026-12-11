/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseFiniteProjection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FinitePushforwardStalkModule
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicIntegralDirectImageCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafStalk

/-! At a geometric point with a unique lift through a finite morphism,
ordinary cohomology of the actual finite derived direct image has the
stalk upstairs. The component is evaluation at the given lift in 03QP. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable (Λ : Type) [CommRing Λ] (B : BigEtaleSite.{0}) {X Y : B.Scheme} (f : X ⟶ Y)
    [IsFinite (B.inclusion.map f)] (s : GeometricPoint Y.obj) (x : GeometricLifts B f s)
    (onlyLift : ∀ z : GeometricLifts B f s, z = x)
local notation "M" => ModuleCat.{1} Λ
local notation "E" => SmallEtale.sheafEquiv B X.obj X.property (M)
local notation "yPt" => Scheme.pointSmallEtale s.hom
local notation "xPt" => Scheme.pointSmallEtale x.val
local notation "G" => etaleModuleDirectImage.{0,0} Λ (B.inclusion.map f)

/-- Evaluation on the given lift is the actual component map of the finite
stalk decomposition on the bounded small étale site. -/
def finiteUniqueLiftComponentIso (F : Sheaf (SmallEtale.topology B X.obj X.property) (M)) :
    etaleStalk B Y.obj Y.property s ((B.smallPushforward f (M)).obj F).obj ≅
      etaleStalk B X.obj X.property (geometricPointLift (B.inclusion.map f) s x) F.obj := by
  letI : Unique (GeometricLifts B f s) := ⟨⟨x⟩, onlyLift⟩
  let m := finitePushforwardStalkLiftHom B f s Λ F x
  have bij := (Equiv.piUnique (fun z : GeometricLifts B f s =>
    ↑(etaleStalk (A := M) B X.obj X.property (geometricPointLift (B.inclusion.map f) s z) F.obj))).bijective.comp
      (bijective_finitePushforwardStalkLiftHom B f s Λ F)
  exact (LinearEquiv.ofBijective m.hom bij).toModuleIso

/-- The same component on Mathlib's small étale site, for sheaves in the
coefficient universe used in the Fourier kernel. -/
def finiteUniqueLiftStalkIso (F : EtaleModules.{0,0} Λ X.obj) :
    (yPt).sheafFiber.obj ((G).obj F) ≅ (xPt).sheafFiber.obj F := by
  let L := (E).inverse.obj F
  let c := (E).counitIso.app F
  let D := (B.smallPushforward f (M)).obj L
  let push := (SmallEtale.sheafEquivFunctorPushforwardBaseChangeIso B f (M)).app L
  let sy := (sheafEquivCompSheafFiberIso.{0,1,0} B Y Λ s).app D
  let sx := (sheafEquivCompSheafFiberIso.{0,1,0} B X Λ (geometricPointLift (B.inclusion.map f) s x)).app L
  exact (yPt).sheafFiber.mapIso (((G).mapIso c.symm) ≪≫ push.symm) ≪≫ sy ≪≫
    finiteUniqueLiftComponentIso Λ B f s x onlyLift L ≪≫ sx.symm ≪≫ (xPt).sheafFiber.mapIso c

/-- In every degree, the finite derived direct image at a singleton
geometric fibre computes ordinary cohomology at that lift. -/
def finiteDerivedUniqueLiftStalkIso (K : DerivedCategory (EtaleModules.{0,0} Λ X.obj)) (n : ℤ) :
    (yPt).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj
      ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (B.inclusion.map f)).obj K)) ≅
      (xPt).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj K) := by
  let c := (finiteDerivedDirectImageIso Λ (B.inclusion.map f)).app K
  let h := DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ Y.obj) n
  exact (yPt).sheafFiber.mapIso (h.mapIso c ≪≫ ((G).mapDerivedCategoryHomologyFunctorIso n).app K) ≪≫
    finiteUniqueLiftStalkIso Λ B f s x onlyLift _

end DimensionGrowth.Fourier
