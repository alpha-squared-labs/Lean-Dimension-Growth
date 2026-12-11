/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceCover
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactCharacterRetract

/-! The trace morphism between represented torsors induces a morphism
of the weighted character sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
local notation "tr" => (Algebra.trace k L).toAddMonoidHom

private theorem sum_trace_fibres {C : Type*} [AddCommMonoid C] (f : k → C) :
    (∑ a : L, f (Algebra.trace k L a)) = Nat.card (tr).ker • ∑ b : k, f b := by
  let e := Equiv.sigmaFiberEquiv (Algebra.trace k L)
  rw [← e.sum_comp, Fintype.sum_sigma]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have card : Fintype.card {a : L // Algebra.trace k L a = b} = Nat.card (tr).ker :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective (f := tr) (Algebra.trace_surjective k L) b))
  change (∑ a : {x : L // Algebra.trace k L x = b}, f (Algebra.trace k L a.val)) = _
  calc
    _ = ∑ _ : {x : L // Algebra.trace k L x = b}, f b := Finset.sum_congr rfl fun a _ ↦ congrArg f a.property
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,card]

variable {A R : Type} [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] [CommRing R]
    (r : A) (et : Algebra.Etale A (Cover k r)) (etL : Algebra.Etale A (Cover L r))
    (ψ : AddChar k R) (χ : AddChar L R) (char_eq : ∀ a, χ a = ψ (Algebra.trace k L a))
local notation "p" => siteTraceCover k L r et etL
local notation "P" => freeSections R (Spec (.of A))
local notation "c" => Nat.card (tr).ker
local notation "N₀" => normEnd r et ψ
local notation "N₁" => normEnd r etL χ

include char_eq in
theorem traceCover_normEnd :
    (N₁) ≫ (P).map (p) = (c) • ((P).map (p) ≫ (N₀)) := by
  simp only [normEnd,Preadditive.sum_comp,Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul]
  simp_rw [← Functor.map_comp,siteTraceCover_deck,char_eq]
  exact sum_trace_fibres (fun b ↦ ψ b • (P).map ((p) ≫ siteDeck k r et b))

def traceCharacterSquare : Arrow.mk (N₁) ⟶ Arrow.mk (N₀) :=
  Arrow.homMk' ((c) • (P).map (p)) ((P).map (p)) (by
    rw [Preadditive.nsmul_comp,traceCover_normEnd r et etL ψ χ char_eq])

/-- Pushforward on the free modules of the two torsors restricts to the
weighted images defining the character sheaves. -/
def traceCharacterMorphism : characterSheaf r etL χ ⟶ characterSheaf r et ψ :=
  (presheafToSheaf _ _).map (image.map (traceCharacterSquare r et etL ψ χ char_eq))

end DimensionGrowth.BettiPhaseGraph
