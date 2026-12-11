/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterOrderLimit
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactScalarRestrictionAction

/-! For a split ring quotient, sectionwise extension of the coefficient
sheaf and compact cohomology split the same scalar idempotent. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom ModuleCat
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S)
local notation "E" => ModuleCat.extendScalars.{0,0,0} p
local notation "U" => ModuleCat.restrictScalars.{0} p
local notation "S₀" => (U).obj (ModuleCat.of S S)
variable {V X : Scheme.{0}}
local notation "Eₛ" => sheafCompose V.smallEtaleTopology (E)
local notation "Uₛ" => restrictCoeff V p

theorem splitCoefficient_hasSheafCompose (s : (S₀) →ₗ[R] R) (section_eq : ∀ a, p (s a) = a) :
    V.smallEtaleTopology.HasSheafCompose (E) := by
  have : ∀ (W : V.Etale) (c : V.smallEtaleTopology.Cover W) (P : V.Etaleᵒᵖ ⥤ ModuleCat.{0} R),
      PreservesLimit (c.index P).multicospan (E) := fun _ _ _ ↦ splitCoefficient_preservesLimit p s section_eq _
  exact hasSheafCompose_of_preservesMulticospan _ _

variable [V.smallEtaleTopology.HasSheafCompose (ModuleCat.extendScalars.{0,0,0} p)]

def splitCoefficientSheafRetract (s : (S₀) →ₗ[R] R) (section_eq : ∀ a, p (s a) = a) :
    Retract ((Eₛ) ⋙ (Uₛ)) (𝟭 (ModSheaf V R)) := by
  let t := splitCoefficientRetract p s section_eq
  exact {
    i := {app F := ⟨Functor.whiskerLeft F.obj t.i⟩
          naturality := fun {F G} f ↦ by
            apply Sheaf.hom_ext
            apply NatTrans.ext
            funext W
            exact t.i.naturality (f.hom.app W) }
    r := {app F := ⟨Functor.whiskerLeft F.obj t.r⟩
          naturality := fun {F G} f ↦ by
            apply Sheaf.hom_ext
            apply NatTrans.ext
            funext W
            exact t.r.naturality (f.hom.app W) }
    retract := by
      apply NatTrans.ext
      funext F
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext W
      exact congrArg (fun f ↦ NatTrans.app f (F.obj.obj W)) t.retract }

theorem splitCoefficientSheaf_projector (s : (S₀) →ₗ[R] R) (section_eq : ∀ a, p (s a) = a) (F : ModSheaf V R) :
    (splitCoefficientSheafRetract p s section_eq).r.app F ≫
      (splitCoefficientSheafRetract p s section_eq).i.app F = s (1 : S) • 𝟙 F := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  exact splitCoefficient_projector p s (F.obj.obj W)

theorem compactModule_map_scalar (j : V ⟶ X) [IsOpenImmersion j] (d : ℕ) (F : ModSheaf V R) (a : R) :
    (fourierCompactModuleFunctor j R d).map (a • 𝟙 F) = a • 𝟙 ((fourierCompactModuleFunctor j R d).obj F) := by
  change (fourierModuleCohomologyFunctor X R d).map ((extensionByZero j R).map (a • 𝟙 F)) = _
  rw [extensionByZero_scalar]
  ext x
  let G := (extensionByZero j R).obj F
  let T := Sheaf.functorH.{0} X.smallEtaleTopology d
  change T.map _ x = T.map (coefficientEnd G a).asHom x
  apply congrArg (fun f : underlyingAbelian G ⟶ underlyingAbelian G ↦ T.map f x)
  apply Sheaf.hom_ext
  ext W y
  rfl

private def retractIso {C : Type*} [Category* C] {M N P : C} (a : Retract M P) (b : Retract N P)
    (same : a.r ≫ a.i = b.r ≫ b.i) : M ≅ N where
  hom := a.i ≫ b.r
  inv := b.i ≫ a.r
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc b.r, ← same]
    simp
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc a.r, same]
    simp

/-- Both coefficient changes are compared over the original ring, naturally
in the sheaf, including the maps of any tower. -/
@[no_expose] def splitCompactRestrictedIso (s : (S₀) →ₗ[R] R) (section_eq : ∀ a, p (s a) = a)
    (j : V ⟶ X) [IsOpenImmersion j] (d : ℕ) :
    ((Eₛ) ⋙ (Uₛ)) ⋙ fourierCompactModuleFunctor j R d ≅
      fourierCompactModuleFunctor j R d ⋙ ((E) ⋙ (U)) := by
  let H := fourierCompactModuleFunctor j R d
  let a : Retract (((Eₛ) ⋙ (Uₛ)) ⋙ H) H :=
    (splitCoefficientSheafRetract p s section_eq).map ((Functor.whiskeringRight _ _ _).obj H)
  let b : Retract (H ⋙ ((E) ⋙ (U))) H :=
    (splitCoefficientRetract p s section_eq).map ((Functor.whiskeringLeft _ _ _).obj H)
  apply retractIso a b
  apply NatTrans.ext
  funext F
  change H.map _ ≫ H.map _ = (extendRestrictScalarsAdj p).unit.app (H.obj F) ≫ (splitCoefficientInclusion p s).app _
  rw [← H.map_comp,splitCoefficientSheaf_projector,splitCoefficient_projector]
  exact compactModule_map_scalar j d F _

end DimensionGrowth.BettiPhaseGraph
