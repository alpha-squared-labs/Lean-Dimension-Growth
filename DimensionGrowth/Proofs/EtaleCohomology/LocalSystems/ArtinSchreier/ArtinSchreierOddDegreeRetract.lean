/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafCoefficientChange
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCoefficients
public import Mathlib.CategoryTheory.Retract

/-! Over the mod-two coefficient group ring the Artin–Schreier line is a
direct summand of the free module sheaf on its actual finite étale cover.
The retraction uses the weighted deck operator and the odd covering degree. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace DimensionGrowth.ArtinSchreierTwist
open FiniteCoefficients

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  (r : A) (et : Algebra.Etale A (Cover k r))
local notation "π" => siteObject k r et

theorem deck_comp_add (a b : k) : (deck k r a).val.comp (deck k r b).val = (deck k r (a+b)).val := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc,(deck k r b).property,(deck k r a).property,(deck k r (a+b)).property]
  · change (deck k r a).val ((deck k r b).val (generator k r)) = (deck k r (a+b)).val (generator k r)
    rw [deck_generator,map_add,deck_generator,deck_generator,map_add,← add_assoc]
    apply congrArg (generator k r + algebraMap k (Cover k r) a + ·)
    exact DFunLike.congr_fun (deck k r a).property (algebraMap k A b)

theorem siteDeck_comp_add (a b : k) : siteDeck k r et a ≫ siteDeck k r et b = siteDeck k r et (a+b) := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg (fun g : Cover k r →+* Cover k r ↦ Spec.map (CommRingCat.ofHom g)) (deck_comp_add r a b)

variable {Λ : Type} [CommRing Λ] (ψ : AddChar k Λ)
local notation "F" => freeSections Λ (Spec (CommRingCat.of A))
local notation "N" => normEnd r et ψ

theorem weightedDeck_norm (a : k) : (ψ a • (F).map (siteDeck k r et a)) ≫ N = N := by
  simp only [normEnd,Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul,smul_smul,
    ← Functor.map_comp,siteDeck_comp_add,← AddChar.map_add_eq_mul]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b ↦ by rw [add_comm b a]; rfl

theorem normEnd_square : N ≫ N = Fintype.card k • N := by
  conv_lhs => lhs; unfold normEnd
  simp only [Preadditive.sum_comp,weightedDeck_norm,Finset.sum_const,Finset.card_univ]

theorem normEnd_modTwo_idempotent (ψ : AddChar k (Level k 1)) (odd : ringChar k ≠ 2) :
    normEnd r et ψ ≫ normEnd r et ψ = normEnd r et ψ := by
  have parity : (Fintype.card k : ZMod 2) = 1 :=
    (ZMod.natCast_mod (Fintype.card k) 2).symm.trans (by rw [FiniteField.odd_card_of_char_ne_two odd]; rfl)
  have card : (Fintype.card k : Level k 1) = 1 := by
    simpa only [map_natCast,map_one] using congrArg (algebraMap (ZMod 2) (Level k 1)) parity
  rw [normEnd_square, ← Nat.cast_smul_eq_nsmul (Level k 1),card,one_smul]

/-- The inclusion and projection are the genuine image arrows of the
weighted deck operator, sheafified on the original small étale site. -/
def modTwoCharacterRetract (ψ : AddChar k (Level k 1)) (odd : ringChar k ≠ 2) :
    Retract (characterSheaf r et ψ) ((presheafToSheaf _ _).obj ((freeSections (Level k 1) _).obj π)) := by
  let norm := normEnd r et ψ
  have idem : norm ≫ norm = norm := normEnd_modTwo_idempotent r et ψ odd
  have split : image.ι norm ≫ factorThruImage norm = 𝟙 _ := by
    apply (cancel_epi (factorThruImage norm)).mp
    apply (cancel_mono (image.ι norm)).mp
    simpa only [Category.assoc,image.fac,image.fac_assoc,Category.id_comp] using idem
  exact (⟨image.ι norm,factorThruImage norm,split⟩ : Retract (image norm) _).map (presheafToSheaf _ _)

end DimensionGrowth.ArtinSchreierTwist
