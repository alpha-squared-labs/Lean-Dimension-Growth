/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.MonodromyModule
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementDegree
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricFrobeniusStalk

/-! Sections on pointed finite Galois covers map naturally to the actual
étale stalk at the end of a path. The maps respect source automorphisms. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Frobenius Opposite
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000

variable {R : Type} [CommRing R] {X : Scheme.{0}} [ConnectedSpace X] {x y : GeometricPoint X}
    (t : finiteEtaleFiberFunctor y ≅ finiteEtaleFiberFunctor x)
local notation "D" => ModuleCat.{1} R
local notation "Φ" => Scheme.pointSmallEtale y.hom
local notation "V" A:arg => (PointedGaloisCover.toEtale x).obj A

@[expose] def monodromyPointOnCover (A : PointedGaloisCover x) : (Φ).fiber.obj (V A) :=
  Over.homMk (t.inv.app A.obj A.basePt).val (t.inv.app A.obj A.basePt).property

private theorem monodromyPointOnCover_map {A C : PointedGaloisCover x} (g : A ⟶ C) :
    (Φ).fiber.map ((PointedGaloisCover.toEtale x).map g) (monodromyPointOnCover t A) =
      monodromyPointOnCover t C := by
  apply Over.OverMorphism.ext
  have hn := ConcreteCategory.congr_hom (t.inv.naturality g.val) A.basePt
  have hg : (finiteEtaleFiberFunctor x).map g.val A.basePt = C.basePt := g.comp
  exact congrArg Subtype.val (hn.symm.trans (congrArg (t.inv.app _) hg))

/-- Evaluate a section on a pointed Galois cover at the lift obtained by
transporting the distinguished point along the inverse of the path. -/
def monodromyToGeometricStalk (F : X.Etaleᵒᵖ ⥤ (D)) :
    ((monodromyAction x).obj F).V ⟶ (Φ).presheafFiber.obj F :=
  colimit.desc ((monodromyDiagram x).obj F)
    { pt := _
      ι := { app := fun A ↦ (Φ).toPresheafFiber (V A.unop) (monodromyPointOnCover t A.unop) F
             naturality := fun A C g ↦ by
               change F.map ((PointedGaloisCover.toEtale x).map g.unop).op ≫ _ = _ ≫ 𝟙 _
               rw [Category.comp_id, GrothendieckTopology.Point.toPresheafFiber_w, monodromyPointOnCover_map] } }

@[reassoc]
theorem ι_monodromyToGeometricStalk (F : X.Etaleᵒᵖ ⥤ (D)) (A : PointedGaloisCover x) :
    colimit.ι ((monodromyDiagram x).obj F) (op A) ≫ monodromyToGeometricStalk t F =
      (Φ).toPresheafFiber (V A) (monodromyPointOnCover t A) F :=
  colimit.ι_desc _ _

/-- The comparison with the geometric stalk intertwines every change of precision. -/
theorem monodromyToGeometricStalk_naturality {F G : X.Etaleᵒᵖ ⥤ (D)} (f : F ⟶ G) :
    ((monodromyAction x).map f).hom ≫ monodromyToGeometricStalk t G =
      monodromyToGeometricStalk t F ≫ (Φ).presheafFiber.map f := by
  apply colimit.hom_ext
  intro A
  rw [← Category.assoc, monodromyAction_map_ι f A, Category.assoc, ι_monodromyToGeometricStalk t G A.unop,
    ← Category.assoc, ι_monodromyToGeometricStalk t F A.unop, GrothendieckTopology.Point.toPresheafFiber_naturality]

/-- At every geometric point, an automorphism of its source is transported
to its arithmetic fundamental-group element on pointed-cover sections. -/
theorem monodromyToGeometricStalk_sourceAut (F : X.Etaleᵒᵖ ⥤ (D))
    (a : GeometricPoint.Hom y y) (σ : EtaleFundamentalGroup X y)
    (hσ : σ.asIso.hom = finiteEtaleFiberMap a) :
    (((monodromyAction x).obj F).ρ (etaleFundamentalGroupMulEquiv t σ)).asHom ≫
        monodromyToGeometricStalk t F =
      monodromyToGeometricStalk t F ≫
        (GrothendieckTopology.Point.Hom.presheafFiber (smallEtalePointHom X a)).app F := by
  apply colimit.hom_ext
  intro A
  rw [← Category.assoc, monodromyAction_ρ_ι F _ A, Category.assoc, ι_monodromyToGeometricStalk t F A.unop,
    ← Category.assoc, ι_monodromyToGeometricStalk t F A.unop,
    GrothendieckTopology.Point.toPresheafFiber_w]
  have hg : (Φ).toPresheafFiber (V A.unop) (monodromyPointOnCover t A.unop) F ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (smallEtalePointHom X a)).app F =
    (Φ).toPresheafFiber (V A.unop) ((smallEtalePointHom X a).hom.app _ (monodromyPointOnCover t A.unop)) F := by
    rw [GrothendieckTopology.Point.Hom.presheafFiber_app]
    exact (Φ).toPresheafFiber_presheafFiberDesc _ _ _ _
  rw [hg]
  congr 1
  apply Over.OverMorphism.ext
  let g := etaleFundamentalGroupMulEquiv t σ
  let b := galoisAutHom x g A.unop
  have hb : (finiteEtaleFiberFunctor x).map b A.unop.basePt = g.asIso.hom.app _ A.unop.basePt :=
    galoisAutHom_pt x g A.unop
  have hn := ConcreteCategory.congr_hom (t.inv.naturality b) A.unop.basePt
  have hc : g.asIso.hom ≫ t.inv = t.inv ≫ σ.asIso.hom := by
    change (t.inv ≫ σ.asIso.hom ≫ t.hom) ≫ t.inv = _
    simp
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hc A.unop.obj) A.unop.basePt
  rw [hσ] at he
  exact congrArg Subtype.val (hn.symm.trans ((congrArg (t.inv.app _) hb).trans he))

end DimensionGrowth.Deligne
