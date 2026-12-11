/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceTorsor

/-! The relative trace on Artin–Schreier roots is represented over the
entire affine base and intertwines the two deck actions on the small site. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Finset Module
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k L : Type) [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
    {A : Type} [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] (r : A)
local notation "coverL" => Cover L r
local notation "q" => Fintype.card k
local notation "n" => finrank k L
local notation "w" => tracePowers (k := k) (n) (generator L r)

def traceCoverPoint : PointsOver k r (algebraMap A (coverL)) :=
  (pointsEquiv k r _).symm ⟨w,by
    rw [tracePowers_equation,← Module.card_eq_pow_finrank (K := k) (V := L),generator_equation]
    rfl⟩

omit [Algebra L A] [IsScalarTower k L A] in
theorem traceCoverPoint_generator : (traceCoverPoint k L r).val (generator k r) = w :=
  congrArg Subtype.val ((pointsEquiv k r _).apply_symm_apply _)

local notation "t" => traceCoverPoint k L r
theorem traceCoverPoint_deck (a : L) :
    (deck L r a).val.comp (t).val = (t).val.comp (deck k r (Algebra.trace k L a)).val := by
  let f := (t).val
  have over (x : A) : f (AdjoinRoot.of _ x) = algebraMap A (coverL) x := DFunLike.congr_fun (t).property x
  apply AdjoinRoot.ringHom_ext
  · ext x
    change (deck L r a).val (f (AdjoinRoot.of _ x)) = f ((deck k r (Algebra.trace k L a)).val (AdjoinRoot.of _ x))
    rw [show (deck k r (Algebra.trace k L a)).val (AdjoinRoot.of _ x) = AdjoinRoot.of _ x from
      DFunLike.congr_fun (deck k r (Algebra.trace k L a)).property x,over]
    exact DFunLike.congr_fun (deck L r a).property x
  · change (deck L r a).val ((t).val (generator k r)) = f ((deck k r (Algebra.trace k L a)).val (generator k r))
    rw [traceCoverPoint_generator,deck_generator,map_add,show f (generator k r) = w from traceCoverPoint_generator ..]
    have scal (b : k) : f (algebraMap k (Cover k r) b) = algebraMap L (coverL) (algebraMap k L b) := by
      change f (AdjoinRoot.of _ (algebraMap k A b)) = _
      rw [over,IsScalarTower.algebraMap_apply k L A]
      rfl
    have h := congrArg (algebraMap L (coverL)) (FiniteField.algebraMap_trace_eq_sum_pow k L a)
    rw [Nat.card_eq_fintype_card] at h
    simp only [map_sum,map_pow] at h
    rw [scal,h]
    simp only [tracePowers,map_sum,map_pow,deck_generator,qpower_add,sum_add_distrib]

variable (et : Algebra.Etale A (Cover k r)) (etL : Algebra.Etale A (Cover L r))
def siteTraceCover : siteObject L r etL ⟶ siteObject k r et :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (t).val)) (by
    change Spec.map (CommRingCat.ofHom (t).val) ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) =
      Spec.map (CommRingCat.ofHom (algebraMap A (coverL)))
    rw [← Spec.map_comp]
    exact congrArg (fun f : A →+* (coverL) ↦ Spec.map (CommRingCat.ofHom f)) (t).property)

theorem siteTraceCover_deck (a : L) :
    siteDeck L r etL a ≫ siteTraceCover k L r et etL =
      siteTraceCover k L r et etL ≫ siteDeck k r et (Algebra.trace k L a) := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (CommRingCat.ofHom (deck L r a).val) ≫ Spec.map (CommRingCat.ofHom (t).val) =
    Spec.map (CommRingCat.ofHom (t).val) ≫ Spec.map (CommRingCat.ofHom (deck k r (Algebra.trace k L a)).val)
  simp only [← Spec.map_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (traceCoverPoint_deck k L r a)

omit [Algebra L A] [IsScalarTower k L A] in
/-- Evaluation on any geometric point of the source gives the trace
polynomial used in the Galois-equivariant line comparison. -/
theorem traceCoverPoint_evaluate {Ω : Type} [Field Ω] (b : A →+* Ω) (x : PointsOver L r b) :
    x.val ((t).val (generator k r)) = tracePowers (k := k) (n) (x.val (generator L r)) := by
  rw [traceCoverPoint_generator]
  simp only [tracePowers,map_sum,map_pow]

end DimensionGrowth.BettiPhaseGraph
