/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneTranslatedFrobenius
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangedFrobenius
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.Picard.FrobeniusTorsion

/-! The coordinate comparison intertwines the actual base changes of the
Stacks geometric Frobenius maps on the arithmetic affine covers. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Frobenius Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EtaleSiteComparison DeckPair
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Affine
variable (E Ω A : Type) [Field E] [Fintype E] [Field Ω] [Algebra E Ω] [CommRing A] [Algebra E A]
local notation "inc" => (Algebra.TensorProduct.includeRight : A →ₐ[E] Ω ⊗[E] A)
local notation "π" => Spec.map (CommRingCat.ofHom (inc).toRingHom)
local notation "b" => Spec.algebraMap Ω (Ω ⊗[E] A)
local notation "f" => Spec.algebraMap E A
local notation "T" => Algebra.TensorProduct.map (AlgHom.id Ω Ω) (FiniteField.frobeniusAlgHom E A)

omit [Fintype E] in
theorem affineGeometricSquare : IsPullback (π) (b) (f) (Spec.algebraMap E Ω) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct E Ω A)).flip

variable (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)

/-- Identification by the two projections of the Cartesian square, valid
over any extension of the finite field. -/
theorem affineGeometricFrobenius_eq :
    baseChangedGeometricFrobenius (affineGeometricSquare E Ω A) p e card =
      Spec.map (CommRingCat.ofHom (T).toRingHom) := by
  let sq := affineGeometricSquare E Ω A
  apply sq.hom_ext
  · rw [baseChangedGeometricFrobenius,IsPullback.lift_fst]
    have absolute : (geometricFrobenius (Over.mk (f)) p e card).left =
        Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom E A).toRingHom) := by
      apply Eq.symm
      exact specMap_eq_absoluteFrobeniusPow _ p e (isInCharacteristic_of_over (Over.mk (f)))
        (fun z ↦ by change z^(Fintype.card E) = _; rw [card])
    rw [absolute,← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ ↦ rfl
  · rw [baseChangedGeometricFrobenius,IsPullback.lift_snd]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun z ↦ ((T).commutes z).symm

end Affine

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
  (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
  {R : Type} [CommRing R] [Algebra E R] (r s : R)
  [Algebra E (Alg k)] (hj : ∀ u : E, algebraMap E (Alg k) u = j u)
  (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "Ω" => Alg k
local notation "U" => deckPairRing k r s
local notation "W" => affineDeckTwistRing j g D r s
local notation "F" A:arg => baseChangedGeometricFrobenius (affineGeometricSquare E Ω A) p e card
local notation "cmp" => Spec.map (CommRingCat.ofHom (arithmeticTwistComparison j g D r s hj).toRingHom)
local notation "deck" => Spec.map (CommRingCat.ofHom (inverseDeckTranslation (E := E) g r s).toRingHom)

/-- On the common geometric scheme the twisted Frobenius is conjugate
to ordinary geometric Frobenius composed with the inverse deck element. -/
theorem arithmeticTwist_geometricFrobenius :
    (F W) ≫ (cmp) = (cmp) ≫ (F U) ≫ (deck) := by
  rw [affineGeometricFrobenius_eq E Ω W p e card,affineGeometricFrobenius_eq E Ω U p e card]
  rw [← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (arithmeticTwistComparison_frobenius j g D r s hj)

end DimensionGrowth.Deligne
