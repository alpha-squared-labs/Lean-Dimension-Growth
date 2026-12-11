/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoIncidenceFrobenius
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients
public import Mathlib.Algebra.Module.ZMod

/-! Scalar restriction for genuine compact cohomology, with the actions
of coefficient multiplication and of any natural geometric endomorphism. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace DimensionGrowth.EtaleCompactSections

variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
variable {B : Type} [CommRing B]

theorem extensionByZero_scalar (M : EtaleLinearHom.ModSheaf U B) (s : B) :
    (extensionByZero j B).map (s • 𝟙 M)=s • 𝟙 ((extensionByZero j B).obj M) := by
  let adj := extensionByZeroAdjunction (R:=B) j
  apply (adj.homEquiv M ((extensionByZero j B).obj M)).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  have comm := adj.unit.naturality (s • 𝟙 M)
  refine comm.symm.trans ?_
  apply Sheaf.hom_ext
  ext V x
  exact (adj.unit.app M).hom.app V |>.hom.map_smul s x

variable {n : ℕ} (h : ZMod n →+* B)
local notation "R" => ZMod n
local notation "res" => ModuleCat.restrictScalars.{0} h
local notation "rX" => sheafCompose X.smallEtaleTopology (res)
local notation "rU" => sheafCompose U.smallEtaleTopology (res)
local notation "E₀" => extensionByZero j R
local notation "E₁" => extensionByZero j B
local notation "Ab" => AddCommGrpCat.{0}
variable (T : Sheaf X.smallEtaleTopology Ab ⥤ Ab) [T.Additive]
local notation "F₀" => realizedLinearFunctor R T
local notation "F₁" => realizedLinearFunctor B T

/-- The underlying abelian realization of a sheaf and of its restriction is
the same. The canonical additive identification is linear over Z/n. -/
def realizedZModRestriction (G : EtaleLinearHom.ModSheaf X B) :
    (F₀).obj ((rX).obj G) ≅ (res).obj ((F₁).obj G) := by
  let f : (F₀).obj ((rX).obj G) →+ (res).obj ((F₁).obj G) := AddMonoidHom.id _
  exact (LinearEquiv.ofBijective (f.toZModLinearMap n) Function.bijective_id).toModuleIso

theorem realizedZModRestriction_action (N : T ⟶ T) (G : EtaleLinearHom.ModSheaf X B) :
    (realizedLinearAction R T N).app ((rX).obj G) ≫ (realizedZModRestriction h T G).hom =
      (realizedZModRestriction h T G).hom ≫ (res).map ((realizedLinearAction B T N).app G) := by
  ext x
  rfl

theorem realizedZModRestriction_scalar (G : EtaleLinearHom.ModSheaf X B) (s : B) :
    (F₀).map ((rX).map (s • 𝟙 G)) ≫ (realizedZModRestriction h T G).hom =
      (realizedZModRestriction h T G).hom ≫ (res).map (s • 𝟙 ((F₁).obj G)) := by
  ext x
  change T.map _ x = T.map (coefficientEnd G s).asHom x
  apply congrArg (fun f : underlyingAbelian G ⟶ underlyingAbelian G ↦ T.map f x)
  apply Sheaf.hom_ext
  ext V y
  rfl

variable {Y : EtaleLinearHom.ModSheaf U (ZMod n)} {G : EtaleLinearHom.ModSheaf U B}

def extendRestrictionIso (u : Y ≅ (rU).obj G) : (E₀).obj Y ≅ (rX).obj ((E₁).obj G) :=
  (E₀).mapIso u ≪≫ ((compactRestrictScalarsIso j h).app G).symm

theorem extendRestriction_scalar (u : Y ≅ (rU).obj G) (p : Y ⟶ Y) (s : B)
    (comm : p ≫ u.hom=u.hom ≫ (rU).map (s • 𝟙 G)) :
    (E₀).map p ≫ (extendRestrictionIso j h u).hom =
      (extendRestrictionIso j h u).hom ≫ (rX).map (s • 𝟙 ((E₁).obj G)) := by
  let b := (compactRestrictScalarsIso j h).inv
  have nat := b.naturality (s • 𝟙 G)
  change (E₀).map ((rU).map (s • 𝟙 G)) ≫ b.app G = b.app G ≫ (rX).map ((E₁).map (s • 𝟙 G)) at nat
  rw [extensionByZero_scalar] at nat
  change (E₀).map p ≫ (E₀).map u.hom ≫ b.app G = ((E₀).map u.hom ≫ b.app G) ≫ _
  rw [←CategoryTheory.Functor.map_comp_assoc,comm,CategoryTheory.Functor.map_comp,Category.assoc,nat,Category.assoc]

/-- The isomorphism compares the ordinary compact group of Y to the
underlying finite-coefficient group of its group-ring description G. -/
def compactZModRestrictionIso (u : Y ≅ (rU).obj G) :
    (E₀ ⋙ F₀).obj Y ≅ (E₁ ⋙ F₁ ⋙ res).obj G :=
  (F₀).mapIso (extendRestrictionIso j h u) ≪≫ realizedZModRestriction h T ((E₁).obj G)

theorem compactZModRestrictionIso_action (u : Y ≅ (rU).obj G) (p : Y ⟶ Y) (s : B)
    (comm : p ≫ u.hom=u.hom ≫ (rU).map (s • 𝟙 G)) (N : T ⟶ T) :
    ((E₀ ⋙ F₀).map p ≫ (realizedLinearAction R T N).app ((E₀).obj Y)) ≫
        (compactZModRestrictionIso j h T u).hom =
      (compactZModRestrictionIso j h T u).hom ≫
        (res).map (s • (realizedLinearAction B T N).app ((E₁).obj G)) := by
  let w := (extendRestrictionIso j h u).hom
  let v := realizedZModRestriction h T ((E₁).obj G)
  let q := (E₀).map p
  let a := (realizedLinearAction R T N)
  let b := (realizedLinearAction B T N).app ((E₁).obj G)
  have move : (F₀).map q ≫ (F₀).map w = (F₀).map w ≫ (F₀).map ((rX).map (s • 𝟙 ((E₁).obj G))) := by
    rw [←CategoryTheory.Functor.map_comp,←CategoryTheory.Functor.map_comp,extendRestriction_scalar j h u p s comm]
  change ((F₀).map q ≫ a.app _) ≫ (F₀).map w ≫ v.hom = ((F₀).map w ≫ v.hom) ≫ (res).map (s • b)
  rw [Category.assoc,←Category.assoc (a.app _),←a.naturality w,Category.assoc,realizedZModRestriction_action,
    ←Category.assoc ((F₀).map q),move,Category.assoc,←Category.assoc ((F₀).map ((rX).map (s • 𝟙 ((E₁).obj G)))),realizedZModRestriction_scalar]
  simp only [v,b,Category.assoc,←CategoryTheory.Functor.map_comp,Linear.smul_comp,Category.id_comp]
end DimensionGrowth.EtaleCompactSections
