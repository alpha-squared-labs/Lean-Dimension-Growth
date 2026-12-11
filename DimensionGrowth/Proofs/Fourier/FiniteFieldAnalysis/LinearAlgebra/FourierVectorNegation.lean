/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAntidiagonalGraph
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! The second projection from the antidiagonal is vector negation,
and is an involution over the original field. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ)
local notation "π" => fourierVectorBase k m
local notation "P" => MvPolynomial (Fin m) k
local notation "V" => Spec (.of (P))
local notation "pair" => pullback (π) (π)
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "var" => (MvPolynomial.X : Fin m → (P))


/-- The involution on the input vector space carried by the square of Fourier transform. -/
@[expose] def vectorNegation : (V) ⟶ (V) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k (P)) (-(var))))

theorem vectorAntidiagonal_second : vectorAntidiagonal k m ≫ (p₂) = vectorNegation k m := by
  exact pullback.lift_snd ..

theorem vectorNegation_involutive : vectorNegation k m ≫ vectorNegation k m = 𝟙 _ := by
  rw [vectorNegation,← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (MvPolynomial.eval₂Hom (algebraMap k (P)) (-(var))).comp
    (MvPolynomial.eval₂Hom (algebraMap k (P)) (-(var))) = RingHom.id _
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,MvPolynomial.algebraMap_eq,MvPolynomial.eval₂Hom_C,RingHom.id_apply]
  · intro i
    simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X',Pi.neg_apply,RingHom.map_neg,neg_neg,RingHom.id_apply]

instance vectorNegation_isIso : IsIso (vectorNegation k m) :=
  ⟨⟨vectorNegation k m, vectorNegation_involutive k m, vectorNegation_involutive k m⟩⟩

instance vectorAntidiagonal_outputIso : IsIso (vectorAntidiagonal k m ≫ (p₂)) := by
  rw [vectorAntidiagonal_second]
  infer_instance

end DimensionGrowth.Fourier
