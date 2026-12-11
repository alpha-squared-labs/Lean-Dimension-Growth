/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierTensorGeometricBaseChange

/-! The finite projection map intertwines the two deck actions with one
comparison on the base, independent of the chosen deck transformation. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped CategoryTheory.Prod
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
  AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
variable (Λ : Type) [CommRing Λ]
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "P" m:arg => etaleModuleDerivedInverseImage.{0,0} Λ m
local notation "F" m:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ m
local notation "T" S:arg => Functor.uncurry.obj (etaleDerivedTensor.{0,0} Λ S)
local notation "μ" m:arg => etaleDerivedInverseImageTensorIso.{0,0} Λ m
local notation "idc" S:arg => deckDerivedId Λ S
variable {X Y : Scheme.{0}} (π : X ⟶ Y) [IsFinite π] (d : X ≅ X) (hd : d.hom ≫ π = π)
local notation "w" => hd.trans (Category.comp_id π).symm
local notation "σ" => etaleModuleDerivedInverseImageSquareIso Λ π (𝟙 Y) π d.hom (w)
local notation "G" => F π

/-- The identity pullback on a tensor product compared with its action on
the two factors. This automorphism is common to all the deck squares. -/
def deckProjectionBaseIso (M K : DerivedCategory (sh Y)) : (T Y).obj (M,K) ≅ (T Y).obj (M,K) :=
  ((idc Y).app _).symm ≪≫ (μ (𝟙 Y)).app (M,K) ≪≫
    (T Y).mapIso (((idc Y).app M).prod ((idc Y).app K))

/-- The descent on the tensor before applying the finite direct image.
The second factor is the pullback of the base input. -/
def deckProjectionTensorDescent (E : DerivedCategory (sh X)) (K : DerivedCategory (sh Y))
    (u : (P d.hom).obj E ⟶ E) :
    (P d.hom).obj ((T X).obj (E,(P π).obj K)) ⟶ (T X).obj (E,(P π).obj K) :=
  (μ d.hom).hom.app (E,(P π).obj K) ≫
    (T X).map (u ×ₘ ((σ).inv.app K ≫ (P π).map ((idc Y).hom.app K)))

private theorem mapPair_action {C D : Type*} [Category* C] [Category* D] (T₀ : C ⥤ C ⥤ D)
    {A B K L : C} (e : A ⟶ B) (v : K ⟶ L) (t : B ⟶ B) :
    (Functor.uncurry.obj T₀).map ((e ≫ t) ×ₘ v) =
      (Functor.uncurry.obj T₀).map (e ×ₘ v) ≫ (T₀.flip.obj L).map t := by
  have h : (e ≫ t) ×ₘ v = (e ×ₘ v) ≫ (t ×ₘ 𝟙 L) := by ext <;> simp
  rw [h,Functor.map_comp]
  simp [Functor.uncurry]

private theorem removeBase {C : Type*} [Category* C] {A B S T₁ : C}
    (i : S ≅ A) (j : T₁ ≅ B) (m : S ⟶ A) (a : A ⟶ A) (b : B ⟶ B) (p : A ⟶ B) (p' : S ⟶ T₁)
    (h : m ≫ a ≫ p = p' ≫ j.hom ≫ b) (n : p' ≫ j.hom = i.hom ≫ p) :
    (i.inv ≫ m) ≫ a ≫ p = p ≫ b := by
  rw [Category.assoc,h,← Category.assoc p',n,Category.assoc,i.inv_hom_id_assoc]

/-- For the actual tensor projection, the normalized deck action before
projection is the finite direct image of descent on the tensor itself. -/
theorem finiteDeck_tensorProjection (E : DerivedCategory (sh X)) (K : DerivedCategory (sh Y))
    (u : (P d.hom).obj E ⟶ E) :
    (deckProjectionBaseIso Λ ((G).obj E) K).hom ≫
        ((etaleDerivedTensor.{0,0} Λ Y).flip.obj K).map (finiteDerivedDeckAction Λ π d hd E u) ≫
        etalePushforwardProjectionMap Λ π E K =
      etalePushforwardProjectionMap Λ π E K ≫ finiteDerivedDeckAction Λ π d hd _
        (deckProjectionTensorDescent Λ π d hd E K u) := by
  let proj := etalePushforwardProjectionMap Λ π E K
  let up := deckProjectionTensorDescent Λ π d hd E K u
  let op := finiteDerivedDeckAction Λ π d hd E u
  let op' := finiteDerivedDeckAction Λ π d hd _ up
  let i := (idc Y).app ((T Y).obj ((G).obj E,K))
  let j := (idc Y).app ((G).obj ((T X).obj (E,(P π).obj K)))
  let m := (μ (𝟙 Y)).hom.app ((G).obj E,K) ≫
    (T Y).map (((idc Y).hom.app ((G).obj E)) ×ₘ ((idc Y).hom.app K))
  have h := phaseProjection_baseChange_descent Λ π (𝟙 Y) π d.hom (w) E K u ((idc Y).hom.app K)
  rw [phaseTensor_deckAction,phaseTensor_deckAction,mapPair_action] at h
  have hs : m ≫ ((etaleDerivedTensor.{0,0} Λ Y).flip.obj K).map op ≫ proj =
      (P (𝟙 Y)).map proj ≫ j.hom ≫ op' := by
    simpa only [m, j, op, op', up, proj, deckProjectionTensorDescent, Iso.app_hom,
      Functor.id_obj, Category.assoc] using h
  change (i.inv ≫ _) ≫ _ ≫ _ = _
  exact removeBase i j m _ op' proj _ hs ((idc Y).hom.naturality proj)

end DimensionGrowth.Fourier
