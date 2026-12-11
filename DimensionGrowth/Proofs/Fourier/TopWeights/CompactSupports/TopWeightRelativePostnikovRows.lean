/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightRelativeExcisionActions
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.LowerShriekGysin

/-! A functorial step of the relative compact-support Leray filtration,
with the graded row identified with an ordinary iterated compact image. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {R : Type} [CommRing R] {W S : Scheme.{0}} (g : W ⟶ S) (J : CompactificationOf (Over.mk g))
local notation "ShW" => EtaleModules.{0,0} R W
local notation "ShS" => EtaleModules.{0,0} R S
local notation "t" => DerivedCategory.Plus.TStructure.t (C:=ShW)
local notation "Φ" => derivedLowerShriek.{0,0} g J R
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (ShS) (i)
local notation "E" a:arg b:arg => DerivedCategory.Plus.homologyFunctor (ShW) (b) ⋙ lowerShriekHomology R g J (a)

/-- After the outer compact direct image, the degree-b graded piece of
the canonical truncation filtration is the actual iterated row. -/
@[expose] def relativePostnikovGradedRowIso (a b i : ℤ) (eq : a+b=i) :
    (t).truncGELT b (b+1) ⋙ (Φ) ⋙ H i ≅ E a b :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor (C:=ShW) b) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq (Φ) a b i eq ≪≫
        (lowerShriekHomologyIsoSingle R g J a).symm)

local notation "T" b:arg i:arg => (t).truncLT (b) ⋙ (Φ) ⋙ H i

/-- First arrow of the canonical triangle between consecutive truncations. -/
@[expose] def relativePostnikovInclusion (b i : ℤ) : T b i ⟶ T (b+1) i :=
  Functor.whiskerRight ((t).natTransTruncLTOfLE b (b+1) (by omega)) ((Φ) ⋙ H i)

/-- The second arrow, landing in the usual iterated compact direct image. -/
@[expose] def relativePostnikovProjection (a b i : ℤ) (eq : a+b=i) : T (b+1) i ⟶ E a b :=
  Functor.whiskerRight (Functor.whiskerLeft ((t).truncLT (b+1)) ((t).truncGEπ b)) ((Φ) ⋙ H i) ≫
    (relativePostnikovGradedRowIso g J a b i eq).hom

/-- At every arithmetic geometric stalk the two consecutive truncations
and the iterated compact row form an exact sequence, naturally in the
entire complex on the intermediate scheme. -/
theorem relativePostnikov_stalkExact (x : GeometricPoint S) (a b i : ℤ) (eq : a+b=i) (K : DerivedCategory.Plus (ShW)) :
    let F := (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} R)
    Function.Exact (F.map ((relativePostnikovInclusion g J b i).app K)).hom
      (F.map ((relativePostnikovProjection g J a b i eq).app K)).hom := by
  let F := (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} R)
  let Tr := ((t).triangleLTLTGELT b (b+1) (by omega)).obj K
  let tr := (Φ).mapTriangle.obj Tr
  have dist := (Φ).map_distinguished Tr ((t).triangleLTLTGELT_distinguished b (b+1) (by omega) K)
  have exactTr := exactAtMarkedGeometricStalk x _ ((H i).map_distinguished_exact tr dist)
  let e := (relativePostnikovGradedRowIso g J a b i eq).app K
  have inj := (F.mapIso e).toLinearEquiv.injective
  simp only [relativePostnikovProjection,NatTrans.comp_app,Functor.map_comp,ModuleCat.hom_comp]
  exact exactTr.comp_injective (F.map e.hom).hom inj (map_zero _)

end DimensionGrowth.Deligne
