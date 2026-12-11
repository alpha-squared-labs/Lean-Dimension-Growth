/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneTwistFunctionFrobenius
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.FrobeniusRestrictionCoherence

/-! The translated Frobenius on the geometric permutation sheaf as a map
to its direct image by the Frobenius of the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Opposite
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] {Y B P V : Scheme.{0}} (p : P ⟶ Y) (v : V ⟶ Y) (s : Y ⟶ B)
local notation "lc" A:arg => locallyConstantCoefficient Λ A
local notation "pf" a:arg => etaleModuleDirectImage.{0,0} Λ a
local notation "pm" a:arg => (lc _) ⋙ (pf a)

/-- Write the direct image along a composite as successive direct images,
for all coefficient modules simultaneously. -/
def coverFunctionDirectImageComp : (pm (p ≫ s)) ≅ (pm p) ⋙ (pf s) :=
  Functor.isoWhiskerLeft (lc P) (etaleModuleDirectImageComp.{0,0} Λ p s (p ≫ s) rfl).symm ≪≫
    (Functor.associator _ _ _).symm

local notation "comp" a:arg => coverFunctionDirectImageComp Λ a s
variable (h : V ⟶ P) (w : h ≫ p = v)
include w in
private theorem comparisonSquare (U : B.Etale) :
    ((smallEtaleBaseChangeComp' v s (v ≫ s) rfl).inv.app U).left ≫
        (pullbackMapNatTrans (p ≫ s) (v ≫ s) h (by rw [← Category.assoc,w])).app U =
      (pullbackMapNatTrans p v h w).app ((smallEtaleBaseChange s).obj U) ≫
        ((smallEtaleBaseChangeComp' p s (p ≫ s) rfl).inv.app U).left := by
  apply pullback.hom_ext
  · simp only [Category.assoc,pullbackMapNatTrans,pullback.map_fst,Category.comp_id,
      smallEtaleBaseChangeComp'_inv_fst,pullback.map_fst_assoc,Category.id_comp]
  · let ps := smallEtaleBaseChangeComp' p s (p ≫ s) rfl
    let vs := smallEtaleBaseChangeComp' v s (v ≫ s) rfl
    have hp := MorphismProperty.Over.w (ps.inv.app U)
    have hv := MorphismProperty.Over.w (vs.inv.app U)
    change (ps.inv.app U).left ≫ pullback.snd U.hom (p ≫ s) =
      pullback.snd ((smallEtaleBaseChange s).obj U).hom p at hp
    change (vs.inv.app U).left ≫ pullback.snd U.hom (v ≫ s) =
      pullback.snd ((smallEtaleBaseChange s).obj U).hom v at hv
    change (_ ≫ _) ≫ _ = (_ ≫ (ps.inv.app U).left) ≫ _
    simp only [Category.assoc,pullbackMapNatTrans,pullback.map_snd,hp]
    exact (Category.assoc (vs.inv.app U).left _ h).symm.trans (congrArg (· ≫ h) hv)

/-- Pullback along a map over the original base remains its ordinary
direct image after composing both cover projections. -/
theorem coverFunctionMap_directImage :
    coverFunctionMap Λ (p ≫ s) (v ≫ s) h (by rw [← Category.assoc,w]) ≫ (comp v).hom =
      (comp p).hom ≫ Functor.whiskerRight (coverFunctionMap Λ p v h w) (pf s) := by
  apply NatTrans.ext
  funext M
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LocallyConstant.ext
  intro x
  let f' : LocallyConstant (pullback U.unop.hom (p ≫ s) : Scheme.{0}) M := f
  exact congrArg (fun a : pullback ((smallEtaleBaseChange s).obj U.unop).hom v ⟶ pullback U.unop.hom (p ≫ s) ↦ f' (a.base x)) (comparisonSquare p v s h w U.unop)

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
  (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
  {R : Type} [CommRing R] [Algebra E R] (r t : R)
  [Algebra E (Alg k)] (hj : ∀ u : E, algebraMap E (Alg k) u = j u)
  (p₀ e : ℕ) [Fact p₀.Prime] [CharP E p₀] (card : Fintype.card E = p₀^e)
local notation "Ω" => Alg k
local notation "U" => deckPairRing k r t
local notation "W" => affineDeckTwistRing j g D r t
local notation "π" A:arg => affineGeometricProjection E Ω R A
local notation "F" A:arg => baseChangedGeometricFrobenius (affineGeometricSquare E Ω A) p₀ e card
local notation "c" => Spec.map (CommRingCat.ofHom (arithmeticTwistComparison j g D r t hj).toRingHom)
local notation "δ" => Spec.map (CommRingCat.ofHom (inverseDeckTranslation (E := E) g r t).toRingHom)
local notation "eq" => arithmeticTwist_geometricOver j g D r t hj
local notation "cmp" => coverFunctionMap Λ (π U) (π W) (c) (eq)
local notation "deck" => coverFunctionMap Λ (π U) (π U) (δ) (geometricInverseDeck_over (E := E) g r t)
local notation "Fr" A:arg => coverFunctionMap Λ (π A) ((π A) ≫ (F R)) (F A)
  (affineGeometricProjection_frobenius E Ω R A p₀ e card) ≫ (coverFunctionDirectImageComp Λ (π A) (F R)).hom

/-- The isomorphism on the geometric cover functions intertwines the
Frobenius maps to the Frobenius direct image, with the deck factor on
the original sheaf. -/
theorem arithmeticTwist_geometricPermutationFrobenius :
    (cmp) ≫ (Fr W) = (deck) ≫ (Fr U) ≫ Functor.whiskerRight (cmp) (pf (F R)) := by
  have rel := arithmeticTwist_functionsFrobenius Λ j g D r t hj p₀ e card
  have h := congrArg (· ≫ (coverFunctionDirectImageComp Λ (π W) (F R)).hom) rel
  simp only [Category.assoc] at h
  rw [coverFunctionMap_directImage Λ (π U) (π W) (F R) (c) (eq)] at h
  simpa only [Category.assoc] using h

end DimensionGrowth.Deligne
