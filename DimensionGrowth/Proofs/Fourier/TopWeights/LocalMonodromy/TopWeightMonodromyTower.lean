/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyStalkIso

/-! Arithmetic monodromy of a tower on the small étale site. All precisions
and their actual transition maps stay in the category of modules over the
original coefficient order. -/
public noncomputable section
open Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.GroupCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {R : Type} [CommRing R] {X : Scheme.{0}} [ConnectedSpace X] (x : GeometricPoint X)

/-- One arithmetic fundamental-group action on the whole monodromy tower.
Its components commute with every transition of the given sheaf tower. -/
@[expose] def arithmeticMonodromyTower (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} R)) : Action (ℕᵒᵖ ⥤ (ModuleCat.{1} R)) (EtaleFundamentalGroup X x) := by
  exact (Action.functorCategoryEquivalence (ℕᵒᵖ ⥤ (ModuleCat.{1} R)) (EtaleFundamentalGroup X x)).inverse.obj
    (F ⋙ sheafToPresheaf _ _ ⋙ monodromyAction x ⋙ (Action.functorCategoryEquivalence (ModuleCat.{1} R) (EtaleFundamentalGroup X x)).functor).flip

variable (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} R))

/-- At every precision the stabilizer of every vector is open. -/
theorem arithmeticMonodromyTower_openStabilizer (m : ℕᵒᵖ) (v : (arithmeticMonodromyTower x F).V.obj m) :
    IsOpen {g : (EtaleFundamentalGroup X x) | ((arithmeticMonodromyTower x F).ρ g).asHom.app m v = v} :=
  isOpen_stabilizer R (EtaleFundamentalGroup X x) ((monodromyModule x R).obj (F.obj m).obj) v

section Path
variable {y : GeometricPoint X} (t : finiteEtaleFiberFunctor y ≅ finiteEtaleFiberFunctor x)
local notation "Φ" => Scheme.pointSmallEtale y.hom

/-- Transport the whole tower from the base point to the geometric stalk at
the beginning of a path. -/
@[expose] def arithmeticMonodromyTowerToStalk :
    (arithmeticMonodromyTower x F).V ⟶ F ⋙ (Φ).sheafFiber where
  app j := monodromyToGeometricStalk t (F.obj j).obj
  naturality _ _ f := monodromyToGeometricStalk_naturality t (F.map f).hom

/-- A geometric-point automorphism acts on the tower by the arithmetic
fundamental-group element obtained using the specified path. -/
theorem arithmeticMonodromyTower_sourceAut (a : GeometricPoint.Hom y y) (σ : EtaleFundamentalGroup X y)
    (hσ : σ.asIso.hom = finiteEtaleFiberMap a) :
    ((arithmeticMonodromyTower x F).ρ (etaleFundamentalGroupMulEquiv t σ)).asHom ≫
        arithmeticMonodromyTowerToStalk x F t =
      arithmeticMonodromyTowerToStalk x F t ≫
        Functor.whiskerLeft F (GrothendieckTopology.Point.Hom.sheafFiber (smallEtalePointHom X a)) :=
  NatTrans.ext (funext fun m ↦ monodromyToGeometricStalk_sourceAut t (F.obj m).obj a σ hσ)
end Path

section LocalConstancy
local instance {Z : Scheme.{0}} (W : Z.Etale) : HasSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} R) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R W

variable {Z : Scheme.{0}} [IrreducibleSpace Z] (hZ : IsGeometricallyUnibranch Z) (z : GeometricPoint Z)
    (U : ℕᵒᵖ ⥤ Sheaf Z.smallEtaleTopology (ModuleCat.{1} R))
    (hU : ∀ m, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R Z.smallEtaleTopology (U.obj m))
include hZ hU in
/-- The finite-type condition on a sheaf level gives finite generation over
the same coefficient order at that level of the monodromy tower. -/
theorem arithmeticMonodromyTower_finite (m : ℕᵒᵖ) : Module.Finite R ((arithmeticMonodromyTower z U).V.obj m) := by
  obtain ⟨A,M,fg,⟨e⟩⟩ := trivializedByPointedGaloisCovers hZ z R (U.obj m) (hU m)
  have : Module.Finite R M := fg
  exact e.finite_monodromy hZ

include hZ hU in
/-- Finite-type local constancy identifies the actual transition maps at
every geometric stalk with those in the monodromy tower. -/
theorem isIso_arithmeticMonodromyTowerToStalk {s : GeometricPoint Z}
    (t : finiteEtaleFiberFunctor s ≅ finiteEtaleFiberFunctor z) :
    IsIso (arithmeticMonodromyTowerToStalk z U t) := by
  have (m : ℕᵒᵖ) : IsIso ((arithmeticMonodromyTowerToStalk z U t).app m) :=
    isIso_monodromyToGeometricStalk hZ t (U.obj m) (hU m)
  exact NatIso.isIso_of_isIso_app _
end LocalConstancy

end DimensionGrowth.Deligne
