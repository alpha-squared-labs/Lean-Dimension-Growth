/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyFractionAction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.BaseChangeUnibranch

/-! Pullback of the actual arithmetic action of a lisse tower. Stacks
0DV6 intertwines every element at each precision and is natural in its
transition maps, so it also intertwines the rational inverse limit. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 490000
attribute [local instance] ModuleCat.hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {R L : Type} [CommRing R] [Field L] (c : R →+* L)
    {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (hX : IsGeometricallyUnibranch X) (hY : IsGeometricallyUnibranch Y)
    (g : Y ⟶ X) (y : GeometricPoint Y) (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} R))
local instance {Z : Scheme.{0}} (W : Z.Etale) : HasSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} R) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R W
variable (lc : ∀ n, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R X.smallEtaleTopology (F.obj n))
local notation "pull" => etaleModuleInverseImage R g
local notation "raw" => arithmeticMonodromyTower (y.map g) F
local notation "overY" => arithmeticMonodromyTower y (F ⋙ (pull))
local notation "rat" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} c

include hX hY lc in
/-- The 0DV6 square on all stages of the original coefficient tower. -/
theorem arithmeticMonodromyTower_inverseImage :
    ∃ e : (raw).V ≅ (overY).V, ∀ σ : EtaleFundamentalGroup Y y,
      ((raw).ρ (etaleFundamentalGroupMap g y σ)).asHom ≫ e.hom = e.hom ≫ ((overY).ρ σ).asHom := by
  let φ (n : ℕᵒᵖ) := monodromyBaseChangeMap g y (F.obj n).obj ((pull).obj (F.obj n)).obj
    ((etaleModuleInverseImageAdj R g).unit.app (F.obj n)).hom
  have iso (n : ℕᵒᵖ) : IsIso (φ n) := isIso_monodromyBaseChangeMap_unit g R hX hY y ⟨F.obj n,lc n⟩
  let e : (raw).V ≅ (overY).V := NatIso.ofComponents (fun n ↦ asIso (φ n)) (by
    intro i j a
    exact monodromyBaseChangeMap_naturality g y (F.map a).hom ((pull).map (F.map a)).hom
      (congrArg (fun t ↦ t.hom) ((etaleModuleInverseImageAdj R g).unit.naturality (F.map a))).symm)
  exact ⟨e, fun σ ↦ NatTrans.ext (funext fun n ↦ monodromyBaseChangeMap_comm g y _ _ _ σ)⟩

include hX hY lc in
/-- At the image base point the entire restricted fraction-field action
is isomorphic to monodromy of the pulled-back coefficient tower. -/
theorem arithmeticMonodromyFraction_inverseImage :
    ∃ e : (arithmeticMonodromyFraction c (y.map g) F).V ≅
        (arithmeticMonodromyFraction c y (F ⋙ (pull))).V, ∀ σ : EtaleFundamentalGroup Y y,
      ((arithmeticMonodromyFraction c (y.map g) F).ρ (etaleFundamentalGroupMap g y σ)).asHom ≫ e.hom =
        e.hom ≫ ((arithmeticMonodromyFraction c y (F ⋙ (pull))).ρ σ).asHom := by
  obtain ⟨e,he⟩ := arithmeticMonodromyTower_inverseImage hX hY g y F lc
  refine ⟨(rat).mapIso e,fun σ ↦ ?_⟩
  exact ((rat).map_comp _ _).symm.trans (((rat).congr_map (he σ)).trans ((rat).map_comp _ _))

end DimensionGrowth.Deligne
