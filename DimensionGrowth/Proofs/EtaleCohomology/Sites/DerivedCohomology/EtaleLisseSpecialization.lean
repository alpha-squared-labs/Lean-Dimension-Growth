/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSpecialization
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic

/-! Specialization is an isomorphism on the locally constant locus.
A single étale neighbourhood trivializing the sheaf at the special
point supplies the same basis at its generization. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} {R : Type} [CommRing R] {F : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)}
  {N : ModuleCat.{0} R} {U : S.Etale}
local notation "LC" => (constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj N
variable (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj N).over U) (P : GrothendieckTopology.Point.{0} S.smallEtaleTopology) (x : P.fiber.obj U)

/-- Identify the stalk with the model of a chosen local trivialization. -/
def trivializationGerm : N ≅ P.sheafFiber.obj F :=
  (P.sheafFiberConstantSheafIso N).symm ≪≫ (P.sheafFiberOverIso x (LC)).symm ≪≫
    (P.over x).sheafFiber.mapIso e.symm ≪≫ P.sheafFiberOverIso x F

private theorem trivializationGerm_hom :
    (trivializationGerm e P x).hom = (toSheafify _ ((Functor.const S.Etaleᵒᵖ).obj N)).app (op U) ≫
      e.inv.hom.app (op (Over.mk (𝟙 U))) ≫ P.toPresheafFiber U x F.obj := by
  let I := Over.mk (𝟙 U)
  let y : (P.over x).fiber.obj I := ⟨x,(FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).mpr (by simp [I])⟩
  rw [trivializationGerm]
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,P.sheafFiberConstantSheafIso_inv N U x]
  rw [Category.assoc]
  have toOver := P.toPresheafFiber_presheafFiberOverIso_inv x (LC).obj I y
  have fromOver := P.toPresheafFiber_presheafFiberOverIso_hom x F.obj I y
  have nat := (P.over x).toPresheafFiber_naturality e.inv.hom I y
  have h₁ := congrArg (· ≫ (P.over x).presheafFiber.map e.inv.hom ≫ (P.presheafFiberOverIso x F.obj).hom) toOver
  have h₂ := congrArg (· ≫ (P.presheafFiberOverIso x F.obj).hom) nat
  have h₃ := congrArg (e.inv.hom.app (op I) ≫ ·) fromOver
  simp only [Category.assoc] at h₁ h₂
  rw [show (P.sheafFiberOverIso x (LC)).inv = (P.presheafFiberOverIso x (LC).obj).inv from
        P.sheafFiberOverNatIso_inv_app x (LC),
      show (P.sheafFiberOverIso x F).hom = (P.presheafFiberOverIso x F.obj).hom from
        P.sheafFiberOverNatIso_hom_app x F]
  exact congrArg ((toSheafify _ ((Functor.const S.Etaleᵒᵖ).obj N)).app (op U) ≫ ·)
    (h₁.trans (h₂.trans h₃))

variable {Φ Ψ : GrothendieckTopology.Point.{0} S.smallEtaleTopology} (u : Ψ ⟶ Φ)

theorem trivializationGerm_specialization (v : Φ.fiber.obj U) :
    (trivializationGerm e Φ v).hom ≫ u.sheafFiber.app F =
      (trivializationGerm e Ψ (u.hom.app U v)).hom := by
  rw [trivializationGerm_hom,trivializationGerm_hom,Category.assoc,Category.assoc]
  exact congrArg (fun a ↦ _ ≫ _ ≫ a) (AffineEtaleStalk.pointMap_germ u F.obj U v)

/-- Every point specialization on an étale locally constant module sheaf
is invertible. Only the neighbourhood of the source stalk is used. -/
theorem lisse_specialization_isIso {P₀ : ObjectProperty (ModuleCat.{0} R)}
    (lisse : F.IsLocallyConstantIn _ P₀) : IsIso (u.sheafFiber.app F) := by
  obtain ⟨v⟩ : Nonempty Φ.fiber.Elements := IsCofiltered.nonempty
  obtain ⟨U,g,member,x,_⟩ := Φ.jointly_surjective _ ((F.isLocallyConstantIn_iff P₀).mp lisse v.obj) v.val
  obtain ⟨N,_,⟨e⟩⟩ := (F.locallyConstantSieve_apply P₀ g).mp member
  have eq := trivializationGerm_specialization e u x
  have : IsIso ((trivializationGerm e Φ x).hom ≫ u.sheafFiber.app F) := eq ▸ inferInstance
  exact IsIso.of_isIso_comp_left (trivializationGerm e Φ x).hom _

end DimensionGrowth.EtaleSpecialization
