/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilOrderBasis
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicSpecialization
import StacksFrontier.Homology.DerivedIndexing.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! Specialization on the ordinary higher direct image with the actual
finite order as a constant dyadic module. In the fixed integral basis its
map on stalks is the diagonal of the original cyclic specialization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleSpecialization EtaleCompactSections BettiPhaseGraph EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {t : Type} [Fintype t] (b : Module.Basis t ℤ_[2] ↥(characterOrder ι ψ)) (m : ℕ)
local notation "Oₘ" => ModuleCat.of ℤ_[2] (characterOrderLevel ι ψ (m+1))
local notation "Zₘ" => (coefficientTower 2).obj (op m)

def orderLevelBiproduct : Oₘ ≅ ⨁ (fun _ : t ↦ Zₘ) :=
  (orderLevelCoordinates ι ψ b (m+1)).toModuleIso ≪≫ (ModuleCat.biproductIsoPi (fun _ : t ↦ Zₘ)).symm

section Additive
variable {C : Type*} [Category* C] [Preadditive C]
    (F G : ModuleCat.{0} ℤ_[2] ⥤ C) [F.Additive] [G.Additive] (α : F ⟶ G)
local notation "e" => orderLevelBiproduct ι ψ b m
local notation "N" => fun _ : t ↦ Zₘ
local notation "eqF" H:arg => (H).mapIso (e) ≪≫ (H).mapBiproduct (N)

/-- Equality for the specialization morphism itself, in finite coordinates. -/
theorem orderLevel_mapByCoordinates : α.app (Oₘ) =
    (eqF F).hom ≫ biproduct.map (f := F.obj ∘ (N)) (g := G.obj ∘ (N)) (fun _ : t ↦ α.app (Zₘ)) ≫ (eqF G).inv := by
  apply (cancel_mono (eqF G).hom).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply biproduct.hom_ext
  intro i
  simp only [Iso.trans_hom,Functor.mapIso_hom,Functor.mapBiproduct_hom,Category.assoc]
  erw [biproduct.map_π (f := F.obj ∘ (N)) (g := G.obj ∘ (N)) (fun _ ↦ α.app (Zₘ)) i]
  erw [biproduct.lift_π,biproduct.lift_π_assoc]
  rw [← F.map_comp_assoc,← G.map_comp]
  exact (α.naturality _).symm

include b in
theorem orderLevel_app_epi [Epi (α.app (Zₘ))] : Epi (α.app (Oₘ)) := by
  rw [orderLevel_mapByCoordinates ι ψ b m F G α]
  infer_instance

include b in
theorem orderLevel_app_isIso [IsIso (α.app (Zₘ))] : IsIso (α.app (Oₘ)) := by
  rw [orderLevel_mapByCoordinates ι ψ b m F G α]
  let d := biproduct.mapIso (f := F.obj ∘ (N)) (g := G.obj ∘ (N)) (fun _ ↦ asIso (α.app (Zₘ)))
  change IsIso ((eqF F).hom ≫ d.hom ≫ (eqF G).inv)
  infer_instance
end Additive

variable {X S : Scheme.{0}} (f : X ⟶ S) (q : ℕ) {Φ Ψ : S.smallEtaleTopology.Point}
    (a : Ψ ⟶ Φ)
local notation "M" => ModuleCat.{0} ℤ_[2]
local notation "P" => (etaleBaseChange f).sheafPushforwardContinuous (M) S.smallEtaleTopology X.smallEtaleTopology
local notation "C₀" => constantSheaf X.smallEtaleTopology (M)
local notation "H" => (C₀) ⋙ (P).rightDerived q
local notation "D" => (directImageTower 2 f q).obj (op m)
local notation "sp" => a.sheafFiber (A := M)
local notation "F₀" => (H) ⋙ Φ.sheafFiber (A := M)
local notation "G₀" => (H) ⋙ Ψ.sheafFiber (A := M)

private theorem orderDirectImage_additive : (H).Additive := by
  let z : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  have : (C₀).Additive := (constantSheafAdj _ _ z).left_adjoint_additive
  have : ((P).rightDerived q).Additive := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (P)).additive q
  infer_instance

/-- Every geometric specialization of the actual direct image with finite
order coefficients inherits surjectivity and invertibility at the same
precision and degree from the cyclic specialization. -/
theorem orderDirectImage_specialization :
    (Epi ((sp).app (D)) → Epi ((sp).app ((H).obj (Oₘ)))) ∧
      (IsIso ((sp).app (D)) → IsIso ((sp).app ((H).obj (Oₘ)))) := by
  classical
  let := characterOrder_dyadicFree ι ψ
  let b := Module.Free.chooseBasis ℤ_[2] ↥(characterOrder ι ψ)
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[2] ↥(characterOrder ι ψ))
  have := orderDirectImage_additive f q
  have : (Φ.sheafFiber (A := M)).Additive := Functor.additive_of_preserves_binary_products _
  have : (Ψ.sheafFiber (A := M)).Additive := Functor.additive_of_preserves_binary_products _
  let α := Functor.whiskerLeft (H) (sp)
  constructor
  · intro h
    have : Epi (α.app (Zₘ)) := h
    exact orderLevel_app_epi ι ψ b m (F₀) (G₀) α
  · intro h
    have : IsIso (α.app (Zₘ)) := h
    exact orderLevel_app_isIso ι ψ b m (F₀) (G₀) α

end DimensionGrowth.Katz.ProjectivePencil
