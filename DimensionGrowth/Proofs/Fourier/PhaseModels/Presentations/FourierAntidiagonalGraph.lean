/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierOuterCoordinates
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! The closed antidiagonal of the outer Fourier pair and its exact
factorization condition for affine points. -/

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

/-- The graph of negation inside the pair of vector spaces. -/
@[expose] def vectorAntidiagonal : (V) ⟶ (pair) := vectorOuterPair k m (var) (-(var))

theorem vectorAntidiagonal_first : vectorAntidiagonal k m ≫ (p₁) = 𝟙 _ := by
  rw [vectorAntidiagonal,vectorOuterPair,pullback.lift_fst,← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact MvPolynomial.ringHom_ext (fun c ↦ MvPolynomial.eval₂Hom_C _ _ c) (fun i ↦ MvPolynomial.eval₂Hom_X' _ _ i)

instance vectorAntidiagonal_closed : IsClosedImmersion (vectorAntidiagonal k m) := by
  have : IsClosedImmersion (vectorAntidiagonal k m ≫ (p₁)) := by rw [vectorAntidiagonal_first]; infer_instance
  exact IsClosedImmersion.of_comp _ (p₁)

variable {A : Type} [CommRing A] [Algebra k A]
local notation "ev" x => Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k A) x))

/-- Every affine pair (x,-x) factors through the actual closed graph. -/
theorem vectorAntidiagonal_factors (x : Fin m → A) :
    (ev x) ≫ vectorAntidiagonal k m = vectorOuterPair k m x (-x) := by
  apply pullback.hom_ext
  · rw [Category.assoc,vectorAntidiagonal_first,Category.comp_id,vectorOuterPair,pullback.lift_fst]
  · rw [Category.assoc,vectorAntidiagonal,vectorOuterPair,vectorOuterPair,pullback.lift_snd,pullback.lift_snd,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    change (MvPolynomial.eval₂Hom (algebraMap k A) x).comp
      (MvPolynomial.eval₂Hom (algebraMap k (P)) (-(var))) = MvPolynomial.eval₂Hom (algebraMap k A) (-x)
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_C,MvPolynomial.algebraMap_eq]
    · intro i
      simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X',Pi.neg_apply,RingHom.map_neg]

/-- At an affine point the antidiagonal coordinate equality gives a lift to
the closed graph over the original field structure. -/
theorem vectorAntidiagonal_lift (b : Spec (.of A) ⟶ (pair)) (base : b ≫ (p₁) ≫ (π) = Spec.algebraMap k A)
    (on : vectorTestCoordinates k m (b ≫ (p₁)) = - vectorTestCoordinates k m (b ≫ (p₂))) :
    ∃ g, g ≫ vectorAntidiagonal k m = b := by
  let x := vectorTestCoordinates k m (b ≫ (p₁))
  let z := vectorTestCoordinates k m (b ≫ (p₂))
  have neg : -x = z := by simp only [x,on,neg_neg,z]
  exact ⟨(ev x),(vectorAntidiagonal_factors k m x).trans ((congrArg (vectorOuterPair k m x) neg).trans (vectorOuterPair_recover k m b base))⟩

end DimensionGrowth.Fourier
