/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicard
public import Mathlib.Algebra.Category.Ring.FilteredColimits

/-! Geometric stalks commute with passage to the unit group. A unit and
its inverse admit representatives on a common neighbourhood; refining
once makes their product exactly one. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev ringUnitsFunctor : CommRingCat.{0} ⥤ AddCommGrpCat.{0} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp

variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
  (O : X.Etaleᵒᵖ ⥤ CommRingCat.{0})
local notation "Φ" => Scheme.pointSmallEtale s
local notation "UO" => O ⋙ ringUnitsFunctor
local notation "germ" => (Φ).toPresheafFiber

/-- A unit germ supplies a unit in the ring of germs. -/
def etaleUnitGermsHom :
    ((Φ).presheafFiber (A := AddCommGrpCat.{0})).obj (UO) ⟶ AddCommGrpCat.of (Additive (((Φ).presheafFiber (A := CommRingCat.{0})).obj O)ˣ) :=
  (Φ).presheafFiberDesc (fun U x ↦ ringUnitsFunctor.map (germ U x O))
    (fun {_ _} f y ↦ (ringUnitsFunctor.map_comp _ _).symm.trans
      (congrArg ringUnitsFunctor.map ((Φ).toPresheafFiber_w f y O)))

@[simp] theorem etaleUnitGermsHom_germ (U : X.Etale) (x : (Φ).fiber.obj U)
    (a : Additive (O.obj (op U))ˣ) :
    etaleUnitGermsHom s O (germ U x (UO) a) =
      Additive.ofMul (Units.map (germ U x O).hom.toMonoidHom a.toMul) :=
  ConcreteCategory.congr_hom ((Φ).toPresheafFiber_presheafFiberDesc (P := (UO)) _ _ U x) a

theorem etaleUnitGermsHom_bijective : Function.Bijective (etaleUnitGermsHom s O) := by
  constructor
  · intro a b h
    obtain ⟨U,x,v,w,rfl,rfl⟩ := (Φ).toPresheafFiber_jointly_surjective₂ (P := (UO)) a b
    change Additive (O.obj (op U))ˣ at v w
    rw [etaleUnitGermsHom_germ, etaleUnitGermsHom_germ] at h
    have h' : germ U x O v.toMul.val = germ U x O w.toMul.val := congrArg Units.val h
    obtain ⟨V,f,y,hy,eq⟩ := ((Φ).toPresheafFiber_eq_iff' U x _ _).mp h'
    apply ((Φ).toPresheafFiber_eq_iff' (P := (UO)) U x v w).mpr
    exact ⟨V,f,y,hy,Units.ext eq⟩
  · intro z
    change Additive (((Φ).presheafFiber (A := CommRingCat.{0})).obj O)ˣ at z
    obtain ⟨U,x,a,b,ha,hb⟩ := (Φ).toPresheafFiber_jointly_surjective₂ (P := O)
      z.toMul.val z.toMul.inv
    have eq : germ U x O (a*b) = germ U x O 1 := by rw [map_mul,ha,hb,z.toMul.val_inv,map_one]
    obtain ⟨V,f,y,hy,hw⟩ := ((Φ).toPresheafFiber_eq_iff' U x _ _).mp eq
    let v : (O.obj (op V))ˣ := Units.mkOfMulEqOne (O.map f.op a) (O.map f.op b)
      (by simpa only [map_mul,map_one] using hw)
    refine ⟨germ V y (UO) (Additive.ofMul v), ?_⟩
    rw [etaleUnitGermsHom_germ]
    apply Units.ext
    change germ V y O (O.map f.op a) = z.toMul.val
    rw [(Φ).toPresheafFiber_w_apply,hy,ha]

/-- Units of the strict local ring are the actual geometric stalk of the unit presheaf. -/
def etaleUnitGermsEquiv :
    ((Φ).presheafFiber (A := AddCommGrpCat.{0})).obj (UO) ≃+ Additive (((Φ).presheafFiber (A := CommRingCat.{0})).obj O)ˣ :=
  AddEquiv.ofBijective (etaleUnitGermsHom s O).hom (etaleUnitGermsHom_bijective s O)

end DimensionGrowth.EtaleCompactSections
