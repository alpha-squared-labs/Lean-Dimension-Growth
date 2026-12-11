/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyFractionAction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PointHomFiberComp

/-! Restricting scalars on the original sheaf diagram commutes with its
entire closed-point Frobenius after taking the inverse limit of stalks. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 470000
attribute [local instance] moduleCat_hasLimitsOfSize

variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {X : Scheme.{0}}
  (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} S X) (x : GeometricPoint X)
local notation "modRes" => ModuleCat.restrictScalars.{1} σ
local notation "shr" => etaleModuleRestrictScalars σ X
local notation "fiber" Λ:arg x:arg => (Scheme.pointSmallEtale (x).hom).sheafFiber (A:=ModuleCat.{1} (Λ))

/-- The underlying module of the inverse limit of the order stalks is the
inverse limit of the underlying modules, including change of sheaf scalars. -/
@[expose] def stalkLimitRestrictionIso :
    limit ((D ⋙ (shr)) ⋙ fiber R x) ≅ (modRes).obj (limit (D ⋙ fiber S x)) :=
  lim.mapIso (Functor.isoWhiskerLeft D ((Scheme.pointSmallEtale x.hom).sheafFiberCompIso (modRes))) ≪≫
    (preservesLimitIso (modRes) (D ⋙ fiber S x)).symm

/-- The same inverse-limit identification respects the geometric Frobenius
at each closed point of finite residue field. -/
theorem stalkLimitRestrictionIso_frobenius (y : X) [Finite (X.residueField y)] :
    limMap (Functor.whiskerLeft (D ⋙ (shr)) (frobeniusStalkFunctor (ModuleCat.{1} R) X y)) ≫
      (stalkLimitRestrictionIso σ D (geometricPointAt X y)).hom =
    (stalkLimitRestrictionIso σ D (geometricPointAt X y)).hom ≫
      (modRes).map (limMap (Functor.whiskerLeft D (frobeniusStalkFunctor (ModuleCat.{1} S) X y))) := by
  let p := Scheme.pointSmallEtale (geometricPointAt X y).hom
  let e := Functor.isoWhiskerLeft D (p.sheafFiberCompIso (modRes))
  let a := Functor.whiskerLeft D (frobeniusStalkFunctor (ModuleCat.{1} S) X y)
  let b := Functor.whiskerLeft (D ⋙ (shr)) (frobeniusStalkFunctor (ModuleCat.{1} R) X y)
  have conj : b ≫ e.hom = e.hom ≫ Functor.whiskerRight a (modRes) := by
    apply NatTrans.ext
    funext m
    exact frobeniusStalk_sheafCompose_comp_presheafFiberCompIso_hom_app (modRes) y (D.obj m)
  have cmp : limMap b ≫ limMap e.hom = limMap e.hom ≫ limMap (Functor.whiskerRight a (modRes)) :=
    (lim.map_comp _ _).symm.trans ((lim.congr_map conj).trans (lim.map_comp _ _))
  have nat := (preservesLimitNatIso (J:=ℕᵒᵖ) (modRes)).inv.naturality a
  change limMap b ≫ (limMap e.hom ≫ _) = (limMap e.hom ≫ _) ≫ _
  rw [←Category.assoc,cmp,Category.assoc,Category.assoc]
  exact congrArg (limMap e.hom ≫ ·) nat

end DimensionGrowth.Deligne
