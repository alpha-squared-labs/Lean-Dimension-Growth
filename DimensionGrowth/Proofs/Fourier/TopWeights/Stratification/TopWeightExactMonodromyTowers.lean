/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyFractionAction
public import StacksFrontier.Algebra.Category.ModuleCat.LimitExactFinite
import Mathlib.RingTheory.Flat.Basic

/-! Exactness of the actual arithmetic action after one takes the inverse
limit of the original finite-precision sheaves and passes to a flat field.
The maps are those of the sheaf diagrams and intertwine the whole group. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.GroupCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] ModuleCat.hasLimitsOfSize

variable {R L : Type} [CommRing R] [Field L] (c : R →+* L)
    {X : Scheme.{0}} [ConnectedSpace X] (x : GeometricPoint X)
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{1} R)
local notation "Γ" => EtaleFundamentalGroup X x
local notation "limₘ" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} R) ⥤ ModuleCat.{1} R)
local notation "base" => ModuleCat.extendScalars.{0,0,1} c

/-- Apply the arithmetic action to a morphism of sheaf towers. -/
@[expose] def arithmeticMonodromyTowerMap {F G : ℕᵒᵖ ⥤ Sh} (a : F ⟶ G) :
    arithmeticMonodromyTower x F ⟶ arithmeticMonodromyTower x G :=
  (Action.functorCategoryEquivalence (ℕᵒᵖ ⥤ ModuleCat.{1} R) (Γ)).inverse.map
    ((flipFunctor _ _ _).map (Functor.whiskerRight a (sheafToPresheaf _ _ ⋙ monodromyAction x ⋙
      (Action.functorCategoryEquivalence (ModuleCat.{1} R) (Γ)).functor)))

/-- The map on the original order monodromy after the inverse limit and
field extension. -/
@[expose] def arithmeticMonodromyFractionMap {F G : ℕᵒᵖ ⥤ Sh} (a : F ⟶ G) :
    arithmeticMonodromyFraction c x F ⟶ arithmeticMonodromyFraction c x G :=
  ((base).mapAction (Γ)).map (((limₘ).mapAction (Γ)).map (arithmeticMonodromyTowerMap x a))

variable [IrreducibleSpace X] (unib : IsGeometricallyUnibranch X)
local instance (V : X.Etale) : HasSheafify (X.smallEtaleTopology.over V) (ModuleCat.{1} R) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} X.smallEtaleTopology R V
local notation "fib" => (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} R)
local notation "lisse" F:arg => ∀ d, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R X.smallEtaleTopology ((F).obj d)
local notation "atₓ" a:arg d:arg => ((fib).map ((a).app d)).hom

include unib in
/-- Exactness on the marked geometric stalk of lisse finite-precision
sheaves gives exactness of their rational arithmetic representations.
Finiteness at each precision removes the derived inverse-limit term. -/
theorem arithmeticMonodromyFractionMap_exact {A M C : ℕᵒᵖ ⥤ Sh} (a : A ⟶ M) (b : M ⟶ C)
    (flat : letI := c.toAlgebra; Module.Flat R L) (la : lisse A) (lm : lisse M) (lc : lisse C)
    (seq : ∀ d, Function.Exact (atₓ a d) (atₓ b d)) (fin : ∀ d, Finite ((fib).obj (A.obj d))) :
    Function.Exact (arithmeticMonodromyFractionMap c x a).hom.hom (arithmeticMonodromyFractionMap c x b).hom.hom := by
  let := c.toAlgebra
  have : Module.Flat R L := flat
  let e {D : ℕᵒᵖ ⥤ Sh} (l : lisse D) (d : ℕᵒᵖ) :
      ((arithmeticMonodromyTower x D).V.obj d) ≅ (fib).obj (D.obj d) := by
    have := isIso_monodromyToGeometricStalk unib (Iso.refl (finiteEtaleFiberFunctor x)) (D.obj d) (l d)
    exact asIso (monodromyToGeometricStalk (Iso.refl (finiteEtaleFiberFunctor x)) (D.obj d).obj)
  have comm {D E : ℕᵒᵖ ⥤ Sh} (lD : lisse D) (lE : lisse E) (t : D ⟶ E) (d : ℕᵒᵖ) :
      (arithmeticMonodromyTowerMap x t).hom.app d ≫ (e lE d).hom = (e lD d).hom ≫ (fib).map (t.app d) :=
    monodromyToGeometricStalk_naturality (Iso.refl (finiteEtaleFiberFunctor x)) (t.app d).hom
  apply Module.Flat.lTensor_exact L
  apply ModuleCat.exact_limMap_of_finite
  · intro d
    apply (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ (atₓ a d) (atₓ b d)
      (e la d).hom.hom (e lm d).hom.hom (e lc d).hom.hom ?_ ?_
      (e la d).toLinearEquiv.surjective (e lm d).toLinearEquiv.bijective (e lc d).toLinearEquiv.injective).mpr (seq d)
    · exact congrArg ModuleCat.Hom.hom (comm la lm a d).symm
    · exact congrArg ModuleCat.Hom.hom (comm lm lc b d).symm
  · intro d
    have := fin d
    exact Finite.of_injective _ (e la d).toLinearEquiv.injective

end DimensionGrowth.Deligne
