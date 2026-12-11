/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericPrecisionRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidualSubquotients
import Mathlib.Algebra.Category.ModuleCat.Subobject

/-! The subobjects in the lisse category of a residual compact row inject
into the submodules of any marked stalk on an irreducible unibranch base. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
attribute [local instance] ModuleCat.hasLimitsOfSize IrreducibleSpace.connectedSpace

variable (R : Type) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{0}} [IrreducibleSpace X] (hX : IsGeometricallyUnibranch X)
    (x : GeometricPoint X)
local notation "P" => ftlcProperty X R
local notation "F" => (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} R)
local instance (V : X.Etale) : HasSheafify (X.smallEtaleTopology.over V) (ModuleCat.{1} R) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} X.smallEtaleTopology R V

omit [IsNoetherianRing R] in
include hX in
/-- Over the original coefficient ring, the stalk functor at a single
geometric point is faithful on finite type locally constant sheaves. -/
theorem faithful_lisse_stalk : ((P).ι ⋙ (F)).Faithful where
  map_injective {A B} a b eqn := by
    let t := Iso.refl (finiteEtaleFiberFunctor x)
    let G := monodromyFTLCFunctor hX (trivializedByPointedGaloisCovers hX x R)
    have : IsIso (monodromyToGeometricStalk t B.obj.obj) := isIso_monodromyToGeometricStalk hX t B.obj B.property
    have h : ((monodromyAction x).map a.hom.hom).hom = ((monodromyAction x).map b.hom.hom).hom := by
      apply (cancel_mono (monodromyToGeometricStalk t B.obj.obj)).mp
      rw [monodromyToGeometricStalk_naturality, monodromyToGeometricStalk_naturality]
      exact congrArg (monodromyToGeometricStalk t A.obj.obj ≫ ·) eqn
    apply G.map_injective
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact Action.hom_ext _ _ h

omit [IsNoetherianRing R] in
include hX in
/-- A finite coefficient quotient and its annihilator give a finite
geometric stalk on the lisse open. -/
theorem finite_lisse_stalk_of_annihilator (A : (P).FullSubcategory) (m : ℕ)
    [Finite (R ⧸ Ideal.span ({(m:R)} : Set R))] (kill : m • 𝟙 A.obj = 0) : Finite ((F).obj A.obj) := by
  let D := (Functor.const (ℕᵒᵖ)).obj A.obj
  have := arithmeticMonodromyTower_finitePrecision hX x D (Opposite.op 0) A.property m kill
  let t := arithmeticMonodromyTowerToStalk x D (Iso.refl (finiteEtaleFiberFunctor x))
  have : IsIso t := isIso_arithmeticMonodromyTowerToStalk hX x D (fun _ ↦ A.property) _
  exact Finite.of_equiv _ ((asIso t).app (Opposite.op 0)).toLinearEquiv.toEquiv

include hX in
/-- A finite stalk implies finiteness of the set of lisse subobjects. -/
theorem finite_lisse_subobjects (A : (P).FullSubcategory) (fin : Finite ((F).obj A.obj)) :
    Finite (Subobject A) := by
  have : (P).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} _ _
  have : PreservesFiniteLimits (P).ι := ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _
  have : AB5OfSize.{0,0} (ModuleCat.{1} R) := AlgebraicGeometry.aB5OfSize_moduleCat_of_univLE.{0,1,0} R
  have : PreservesFiniteLimits (F) := inferInstance
  let G := (P).ι ⋙ (F)
  have : G.Faithful := faithful_lisse_stalk R hX x
  have : Finite (Submodule R ((F).obj A.obj)) := Finite.of_injective (fun N ↦ (N : Set ((F).obj A.obj))) SetLike.coe_injective
  have : Finite (Subobject (G.obj A)) := Finite.of_injective _ (ModuleCat.subobjectModule ((F).obj A.obj)).injective
  exact finite_subobjects_of_functor G A

end DimensionGrowth.Deligne
