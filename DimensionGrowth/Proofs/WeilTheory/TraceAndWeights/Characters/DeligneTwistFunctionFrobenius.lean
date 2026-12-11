/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneTwistGeometricSheaves

/-! Geometric Frobenius on the direct images of functions on the two
affine covers. All comparisons act on arbitrary locally constant
coefficient functions and commute with change of coefficient module. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]

/-- Pullback of functions in a diagram of covers over the same base. -/
def coverFunctionMap {S P W : Scheme.{0}} (p : P ⟶ S) (w : W ⟶ S) (t : W ⟶ P) (ht : t ≫ p = w) :
    locallyConstantCoefficient Λ P ⋙ etaleModuleDirectImage.{0,0} Λ p ⟶
      locallyConstantCoefficient Λ W ⋙ etaleModuleDirectImage.{0,0} Λ w where
  app M := locallyConstantPushforwardMap Λ M p w t ht
  naturality _ _ _ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    rfl

theorem coverFunctionMap_comp {S P W T : Scheme.{0}} (p : P ⟶ S) (w : W ⟶ S) (u : T ⟶ S)
    (a : W ⟶ P) (ha : a ≫ p = w) (b : T ⟶ W) (hb : b ≫ w = u) :
    coverFunctionMap Λ p w a ha ≫ coverFunctionMap Λ w u b hb =
      coverFunctionMap Λ p u (b ≫ a) (by rw [Category.assoc,ha,hb]) := by
  apply NatTrans.ext
  funext M
  exact locallyConstantPushforwardMap_comp Λ M p w u a ha b hb

section Geometric
variable (E Ω R A : Type) [Field E] [Fintype E] [Field Ω] [Algebra E Ω] [CommRing R] [Algebra E R]
  [CommRing A] [Algebra R A] [Algebra E A] [IsScalarTower E R A]
  (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "F" T:arg => baseChangedGeometricFrobenius (affineGeometricSquare E Ω T) p e card
local notation "π" => affineGeometricProjection E Ω R A

theorem affineGeometricProjection_frobenius : (F A) ≫ (π) = (π) ≫ (F R) := by
  rw [affineGeometricFrobenius_eq,affineGeometricFrobenius_eq]
  unfold affineGeometricProjection
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  let T := Algebra.TensorProduct.map (AlgHom.id Ω Ω) (Algebra.algHom E R A)
  let φ (B : Type) [CommRing B] [Algebra E B] := Algebra.TensorProduct.map (AlgHom.id Ω Ω) (FiniteField.frobeniusAlgHom E B)
  change ((φ A).comp T).toRingHom = (T.comp (φ R)).toRingHom
  apply congrArg AlgHom.toRingHom
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro x
    exact (((φ A).comp T).commutes x).trans ((T.comp (φ R)).commutes x).symm
  · apply AlgHom.ext
    intro x
    change Algebra.TensorProduct.includeRight (R := E) (A := Ω) ((algebraMap R A x)^(Fintype.card E)) =
      Algebra.TensorProduct.includeRight (R := E) (A := Ω) (algebraMap R A (x^(Fintype.card E)))
    rw [map_pow (algebraMap R A)]
end Geometric

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
  (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
  {R : Type} [CommRing R] [Algebra E R] (r s : R)
  [Algebra E (Alg k)] (hj : ∀ u : E, algebraMap E (Alg k) u = j u)
  (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "Ω" => Alg k
local notation "U" => deckPairRing k r s
local notation "W" => affineDeckTwistRing j g D r s
local notation "π" A:arg => affineGeometricProjection E Ω R A
local notation "F" A:arg => baseChangedGeometricFrobenius (affineGeometricSquare E Ω A) p e card
local notation "c" => Spec.map (CommRingCat.ofHom (arithmeticTwistComparison j g D r s hj).toRingHom)
local notation "δ" => Spec.map (CommRingCat.ofHom (inverseDeckTranslation (E := E) g r s).toRingHom)
local notation "cmp" => arithmeticTwist_geometricOver j g D r s hj
local notation "overF" A:arg => affineGeometricProjection_frobenius E Ω R A p e card

omit [Fintype E] [Algebra k E] in
theorem geometricInverseDeck_over : (δ) ≫ (π U) = (π U) := by
  unfold affineGeometricProjection
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  let T := Algebra.TensorProduct.map (AlgHom.id Ω Ω) (Algebra.algHom E R (U))
  change ((inverseDeckTranslation (E := E) g r s).comp T).toRingHom = T.toRingHom
  apply congrArg AlgHom.toRingHom
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro x
    exact (((inverseDeckTranslation (E := E) g r s).comp T).commutes x).trans (T.commutes x).symm
  · apply AlgHom.ext
    intro x
    change inverseDeckTranslation (E := E) g r s (DeckPair.chart (k := k) (E := E) Ω r s x) = _
    simp only [inverseDeckTranslation,DeckPair.translate_chart]
    rfl

private theorem coverMapCongr {S P V : Scheme.{0}} (p : P ⟶ S) (w : V ⟶ S) {a b : V ⟶ P}
    (ha : a ≫ p = w) (hb : b ≫ p = w) (eq : a = b) :
    coverFunctionMap Λ p w a ha = coverFunctionMap Λ p w b hb := by subst b; rfl

/-- In function coefficients the translated Frobenius is conjugate to
the composite of the original Frobenius and inverse deck action. The
comparison over the base Frobenius uses the same translation of roots. -/
theorem arithmeticTwist_functionsFrobenius :
    coverFunctionMap Λ (π U) (π W) (c) (cmp) ≫
      coverFunctionMap Λ (π W) ((π W) ≫ (F R)) (F W) (overF W) =
    coverFunctionMap Λ (π U) (π U) (δ) (geometricInverseDeck_over (E := E) g r s) ≫
      coverFunctionMap Λ (π U) ((π U) ≫ (F R)) (F U) (overF U) ≫
      coverFunctionMap Λ ((π U) ≫ (F R)) ((π W) ≫ (F R)) (c) (by
        rw [← Category.assoc]
        exact congrArg (· ≫ (F R)) (show (c) ≫ (π U) = π W from cmp)) := by
  simp only [coverFunctionMap_comp]
  apply coverMapCongr
  simpa only [Category.assoc] using arithmeticTwist_geometricFrobenius j g D r s hj p e card

end DimensionGrowth.Deligne
