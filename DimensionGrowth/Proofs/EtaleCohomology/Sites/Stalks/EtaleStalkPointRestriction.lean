/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDeckStalkTransport
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint

/-! Scalar actions on geometric stalks survive extension of the separably
closed source and inverse image of the original sheaf. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
open AffineEtaleStalk
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {A L Ω E R : Type} [CommRing A] [Field L] [Field Ω] [Field E] [IsSepClosed Ω] [IsSepClosed E]
  [Algebra L E] [Algebra L Ω] [Algebra E Ω] [IsScalarTower L E Ω] [Normal L E] [CommRing R]
  (a : A →+* L) (F : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} R))
local notation "base" C:arg => Spec.map (CommRingCat.ofHom ((algebraMap L C).comp a))
local notation "auto" g:arg => Spec.map (CommRingCat.ofHom (AlgEquiv.toRingEquiv g).toRingHom)
local notation "inc" => Spec.map (CommRingCat.ofHom (algebraMap E Ω))

/-- Restriction of automorphisms along an extension of separably closed
sources does not change their scalar action on a geometric stalk. -/
theorem stalkScalar_of_restrictNormal (g : Gal(Ω/L)) (c : R)
    (h : ∀ v, (pointMap a (g.restrictNormal E)).sheafFiber.app F v = c • v) :
    ∀ v, (pointMap a g).sheafFiber.app F v = c • v := by
  let P := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.toPointFunctor (Spec (.of A))
  let v : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of A)) := ⟨E,base E⟩
  let w : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of A)) := ⟨Ω,base Ω⟩
  let f : w ⟶ v := ⟨inc, by
    rw [← Spec.map_comp]
    congr 2
    ext z
    exact (IsScalarTower.algebraMap_apply L E Ω (a z)).symm⟩
  let m := P.map f
  have eq : pointMap a g ≫ m = m ≫ pointMap a (g.restrictNormal E) := by
    ext U y
    apply Over.OverMorphism.ext
    change (auto g) ≫ (inc) ≫ y.left = (inc) ≫ (auto (g.restrictNormal E)) ≫ y.left
    simp only [← Category.assoc,← Spec.map_comp]
    apply congrArg (· ≫ y.left)
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun z ↦ (AlgEquiv.restrictNormal_commutes g E z).symm
  have nat := congrArg (fun z ↦ (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} R) z).app F) eq
  simp only [GrothendieckTopology.Point.Hom.sheafFiber_comp,NatTrans.comp_app] at nat
  let e := (asIso (m.sheafFiber.app F)).toLinearEquiv
  intro z
  obtain ⟨y,rfl⟩ := e.surjective z
  exact (ConcreteCategory.congr_hom nat y).trans ((congrArg e (h y)).trans (e.map_smul c y))

variable {X Y : Scheme.{0}} {Ω' : Type} [Field Ω'] [IsSepClosed Ω'] (s : Spec (.of Ω') ⟶ X)
    (f : X ⟶ Y) (p : Spec (.of Ω') ⟶ Y) (proj : s ≫ f = p)
    (α : Scheme.pointSmallEtale s ⟶ Scheme.pointSmallEtale s)
    (β : Scheme.pointSmallEtale p ⟶ Scheme.pointSmallEtale p)
    (b : Spec (.of Ω') ⟶ Spec (.of Ω'))
    (hs : ∀ U y, (α.hom.app U y).left = b ≫ y.left)
    (hp : ∀ U y, (β.hom.app U y).left = b ≫ y.left)

include hs hp in
/-- A given source automorphism acts identically under the actual
geometric stalk comparison for any inverse image of coefficient sheaves. -/
theorem arithmeticPointStalkIso_pointMap (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)) :
    let e := (arithmeticPointStalkIso (A := ModuleCat.{0} R) s f p proj).app F
    e.inv ≫ α.sheafFiber.app ((arithmeticPullback f (ModuleCat.{0} R)).obj F) =
      β.sheafFiber.app F ≫ e.inv := by
  intro e
  let Φ := Scheme.pointSmallEtale s
  let Ψ := Scheme.pointSmallEtale p
  let B := etaleBaseChange f
  let G := (arithmeticPullback f (ModuleCat.{0} R)).obj F
  apply Ψ.presheafFiber_hom_ext
  intro U y
  have germ (x : Ψ.fiber.obj U) : Ψ.toPresheafFiber U x F.obj ≫ e.inv =
      _ ≫ Φ.toPresheafFiber (B.obj U) (arithmeticPointLift s f p proj U x) G.obj :=
    Φ.toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app B (arithmeticPointFiberIso s f p proj) _ F U x
  have lift : α.hom.app (B.obj U) (arithmeticPointLift s f p proj U y) =
      arithmeticPointLift s f p proj U (β.hom.app U y) := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [hs,Category.assoc]
      change b ≫ pullback.lift _ _ _ ≫ _ = pullback.lift _ _ _ ≫ _
      rw [pullback.lift_fst,pullback.lift_fst,hp]
    · exact (Over.w _).trans (Over.w _).symm
  change Ψ.toPresheafFiber U y F.obj ≫ e.inv ≫ α.presheafFiber.app G.obj =
    Ψ.toPresheafFiber U y F.obj ≫ β.presheafFiber.app F.obj ≫ e.inv
  rw [← Category.assoc,germ,Category.assoc,AffineEtaleStalk.pointMap_germ,lift,
    ← Category.assoc _ (β.presheafFiber.app F.obj) _,AffineEtaleStalk.pointMap_germ,germ]

end DimensionGrowth.EtaleCompactSections
