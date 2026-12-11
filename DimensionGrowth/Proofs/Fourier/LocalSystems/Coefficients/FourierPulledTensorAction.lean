/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierTensorPulledInputs
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseUpperDescent
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckTensorProjection
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckProjectionInput

/-! Finite deck action on the full tensor when the coefficient descends from
the base. Comparing with zero translation removes the common endomorphism. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped CategoryTheory.Prod
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
  RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{0}} (π : X ⟶ Y) (d : X ≅ X) (hd : d.hom ≫ π = π)
local notation "P" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "T" S:arg => Functor.uncurry.obj (etaleDerivedTensor.{0,0} Λ S)
local notation "μ" f:arg => etaleDerivedInverseImageTensorIso.{0,0} Λ f
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "inp" K:arg => deckProjectionInputDescent Λ π d.hom hd K
local notation "σ" => etaleModuleDerivedInverseImageSquareIso Λ π (𝟙 Y) π d.hom (hd.trans (Category.comp_id π).symm)
local notation "ι" => deckDerivedId Λ Y

/-- A common identification of the upstairs tensor with pullback of the base tensor. -/
def phaseTensorPulledIso {A : DerivedCategory (sh Y)} {E : DerivedCategory (sh X)} (c : (P π).obj A ≅ E)
    (K : DerivedCategory (sh Y)) : (P π).obj ((T Y).obj (A,K)) ≅ (T X).obj (E,(P π).obj K) :=
  (μ π).app (A,K) ≪≫ (T X).mapIso (c.prod (Iso.refl _))

/-- Descent on the input factor is natural in every base morphism. -/
theorem deckProjectionInput_naturality {V W : DerivedCategory (sh Y)} (f : V ⟶ W) :
    inp V ≫ (P π).map f = (P d.hom).map ((P π).map f) ≫ inp W := by
  have nat := (ι).hom.naturality f
  change (P (𝟙 Y)).map f ≫ (ι).hom.app W = (ι).hom.app V ≫ f at nat
  have sq := (σ).inv.naturality f
  change (P d.hom).map ((P π).map f) ≫ (σ).inv.app W =
    (σ).inv.app V ≫ (P π).map ((P (𝟙 Y)).map f) at sq
  change ((σ).inv.app V ≫ (P π).map ((ι).hom.app V)) ≫ _ = _ ≫ (σ).inv.app W ≫ _
  rw [Category.assoc,← (P π).map_comp,← nat,(P π).map_comp,← Category.assoc,← sq,Category.assoc]

private theorem coefficientNat {A : DerivedCategory (sh Y)} {E : DerivedCategory (sh X)} (c : (P π).obj A ≅ E)
    (K : DerivedCategory (sh Y)) (u : (P d.hom).obj E ⟶ E) (eq : inp A ≫ c.hom = (P d.hom).map c.hom ≫ u) :
    (P d.hom).map ((T X).map (c.hom ×ₘ 𝟙 ((P π).obj K))) ≫ deckProjectionTensorDescent Λ π d hd E K u =
      deckProjectionTensorDescent Λ π d hd ((P π).obj A) K (inp A) ≫ (T X).map (c.hom ×ₘ 𝟙 ((P π).obj K)) := by
  have nat := (μ d.hom).hom.naturality (c.hom ×ₘ 𝟙 ((P π).obj K))
  change (P d.hom).map ((T X).map _) ≫ (μ d.hom).hom.app (E,_) =
    (μ d.hom).hom.app (_,_) ≫ (T X).map ((P d.hom).map c.hom ×ₘ (P d.hom).map (𝟙 _)) at nat
  rw [(P d.hom).map_id] at nat
  have pair : ((P d.hom).map c.hom ×ₘ 𝟙 _) ≫ (u ×ₘ inp K) =
      (inp A ×ₘ inp K) ≫ (c.hom ×ₘ 𝟙 _) := by ext <;> simp [eq]
  change _ ≫ (μ d.hom).hom.app (E,_) ≫ (T X).map (u ×ₘ inp K) =
    ((μ d.hom).hom.app (_,_) ≫ (T X).map (inp A ×ₘ inp K)) ≫ _
  rw [← Category.assoc,nat,Category.assoc,← (T X).map_comp,pair,(T X).map_comp,Category.assoc]

/-- Under the common isomorphism the full descent is the base input descent
followed by the same endomorphism for every deck transformation. -/
theorem phasePulledTensor_descent {A : DerivedCategory (sh Y)} {E : DerivedCategory (sh X)} (c : (P π).obj A ≅ E)
    (K : DerivedCategory (sh Y)) (u : (P d.hom).obj E ⟶ E) (eq : inp A ≫ c.hom = (P d.hom).map c.hom ≫ u) :
    (P d.hom).map (phaseTensorPulledIso Λ π c K).hom ≫ deckProjectionTensorDescent Λ π d hd E K u =
      (inp ((T Y).obj (A,K)) ≫ (P π).map (deckProjectionBaseIso Λ A K).hom) ≫ (phaseTensorPulledIso Λ π c K).hom := by
  change (P d.hom).map ((μ π).hom.app (A,K) ≫ (T X).map (c.hom ×ₘ 𝟙 _)) ≫ _ =
    (_ ≫ _) ≫ (μ π).hom.app (A,K) ≫ (T X).map (c.hom ×ₘ 𝟙 _)
  rw [(P d.hom).map_comp,Category.assoc,coefficientNat Λ π d hd c K u eq,
    ← Category.assoc,phaseDeckTensor_twoInputs]
  simp only [Category.assoc]

local notation "F" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ π
variable [IsFinite π]
local notation "op" M:arg v:arg => finiteDerivedDeckAction Λ π d hd M v

private theorem actionPost (M : DerivedCategory (sh X)) (v : (P d.hom).obj M ⟶ M) (t : M ⟶ M) :
    op M (v ≫ t) = op M v ≫ (F).map t := by
  apply (cancel_epi ((ι).hom.app ((F).obj M))).mp
  rw [← finiteDerivedDeckAction_baseChange,← Category.assoc,← finiteDerivedDeckAction_baseChange,
    (F).map_comp,Category.assoc]

/-- After observing the finite direct image, a fixed input action leaves
only one explicit base endomorphism on the upstairs tensor, independent of translation. -/
theorem phasePulledTensor_observed {A : DerivedCategory (sh Y)} {E : DerivedCategory (sh X)} (c : (P π).obj A ≅ E)
    (K : DerivedCategory (sh Y)) (u : (P d.hom).obj E ⟶ E) (eq : inp A ≫ c.hom = (P d.hom).map c.hom ≫ u)
    (j : (T Y).obj (A,K) ≅ K) {Z : Type*} [Category* Z] (O : DerivedCategory (sh Y) ⥤ Z)
    (fixed : O.map (op ((P π).obj K) (inp K)) = 𝟙 _) :
    O.map (op _ (deckProjectionTensorDescent Λ π d hd E K u)) =
      O.map (((F).mapIso (phaseTensorPulledIso Λ π c K)).inv ≫
        (F).map ((P π).map (deckProjectionBaseIso Λ A K).hom) ≫
          ((F).mapIso (phaseTensorPulledIso Λ π c K)).hom) := by
  let W := (T Y).obj (A,K)
  let V := (P π).obj W
  let a := inp W
  let b := (P π).map (deckProjectionBaseIso Λ A K).hom
  let t := phaseTensorPulledIso Λ π c K
  let J := (F).mapIso ((P π).mapIso j)
  have move := finiteDerivedDeckAction_naturality Λ π d hd ((P π).map j.hom) a (inp K)
    (deckProjectionInput_naturality Λ π d hd j.hom)
  have obs : O.map (op V a) = 𝟙 _ := by
    apply (cancel_mono (O.mapIso J).hom).mp
    change O.map _ ≫ O.map ((F).map ((P π).map j.hom)) = 𝟙 _ ≫ _
    rw [← O.map_comp,move,O.map_comp,fixed,Category.comp_id,Category.id_comp]
    rfl
  have rel := finiteDerivedDeckAction_naturality Λ π d hd t.hom (a ≫ b)
    (deckProjectionTensorDescent Λ π d hd E K u) (phasePulledTensor_descent Λ π d hd c K u eq).symm
  rw [actionPost] at rel
  apply (cancel_epi (O.mapIso ((F).mapIso t)).hom).mp
  change O.map ((F).map t.hom) ≫ O.map _ = O.map ((F).map t.hom) ≫ O.map _
  rw [← O.map_comp,← rel,O.map_comp,O.map_comp,obs,Category.id_comp]
  change _ = O.map ((F).map t.hom) ≫ O.map (((F).mapIso t).inv ≫ (F).map b ≫ (F).map t.hom)
  rw [← O.map_comp,← O.map_comp]
  exact congrArg O.map (((F).mapIso t).hom_inv_id_assoc _).symm
end DimensionGrowth.Fourier
