/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricPermutationTwist
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedImmersionTwistCompat

/-! The translated cover on the fibre product used by the canonical
compact-support Frobenius construction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Affine
variable (E Ω A : Type) [Field E] [Field Ω] [Algebra E Ω] [CommRing A] [Algebra E A]
local notation "obj" T:arg => Over.mk (Spec.algebraMap E T)
abbrev affineFieldBaseChangeIso :
    Spec (.of (Ω ⊗[E] A)) ≅ fieldBaseChange (obj A) Ω :=
  (affineGeometricSquare E Ω A).isoPullback

@[reassoc] theorem affineFieldBaseChangeIso_fst :
    (affineFieldBaseChangeIso E Ω A).hom ≫ pullback.fst (obj A).hom (specAlgebraMap E Ω) =
      affineScalarProjection E Ω A := (affineGeometricSquare E Ω A).isoPullback_hom_fst

@[reassoc] theorem affineFieldBaseChangeIso_snd :
    (affineFieldBaseChangeIso E Ω A).hom ≫ pullback.snd (obj A).hom (specAlgebraMap E Ω) =
      Spec.algebraMap Ω (Ω ⊗[E] A) := (affineGeometricSquare E Ω A).isoPullback_hom_snd

variable [Fintype E] (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "v" T:arg => affineFieldBaseChangeIso E Ω T
theorem affineFieldBaseChangeIso_frobenius :
    baseChangedGeometricFrobenius (affineGeometricSquare E Ω A) p e card ≫ (v A).hom =
      (v A).hom ≫ geometricFrobeniusBaseChange (obj A) Ω p e card := by
  apply pullback.hom_ext
  · simp only [Category.assoc,affineFieldBaseChangeIso_fst,
      geometricFrobeniusBaseChange_comp_fst,affineFieldBaseChangeIso_fst_assoc,
      baseChangedGeometricFrobenius,affineScalarProjection,IsPullback.lift_fst]
  · simp only [Category.assoc,affineFieldBaseChangeIso_snd,
      geometricFrobeniusBaseChange_comp_snd,baseChangedGeometricFrobenius,IsPullback.lift_snd]

variable (R : Type) [CommRing R] [Algebra E R] [Algebra R A] [IsScalarTower E R A]
def arithmeticCoverProjection : (obj A) ⟶ (obj R) :=
  Over.homMk (Spec.algebraMap R A) (by
    change Spec.algebraMap R A ≫ Spec.algebraMap E R = Spec.algebraMap E A
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq E R A).symm))

omit [Fintype E] in
theorem affineFieldBaseChangeIso_projection :
    affineGeometricProjection E Ω R A ≫ (v R).hom =
      (v A).hom ≫ fieldBaseChangeMap (arithmeticCoverProjection E A R) Ω := by
  apply pullback.hom_ext
  · simp only [Category.assoc,affineFieldBaseChangeIso_fst,
      fieldBaseChangeMap_comp_fst,fieldBaseChangeProj,affineFieldBaseChangeIso_fst_assoc]
    exact (affineGeometricCoverSquare E Ω R A).w
  · simp only [Category.assoc,affineFieldBaseChangeIso_snd,
      fieldBaseChangeMap_comp_snd]
    unfold affineGeometricProjection Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Algebra.TensorProduct.map
      (AlgHom.id Ω Ω) (Algebra.algHom E R A)).commutes))
/-- The endomorphism on the arithmetic affine scheme attached to its algebra endomorphism. -/
def arithmeticAffineEnd (h : A →ₐ[E] A) : (obj A) ⟶ (obj A) :=
  Over.homMk (Spec.map (CommRingCat.ofHom h.toRingHom)) (by
    change _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h.commutes)))

omit [Fintype E] in
theorem affineFieldBaseChangeIso_end (h : A →ₐ[E] A) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id Ω Ω) h).toRingHom) ≫ (v A).hom =
      (v A).hom ≫ fieldBaseChangeMap (arithmeticAffineEnd E A h) Ω := by
  apply pullback.hom_ext
  · simp only [Category.assoc,affineFieldBaseChangeIso_fst,fieldBaseChangeMap_comp_fst,fieldBaseChangeProj,
      affineFieldBaseChangeIso_fst_assoc]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
  · simp only [Category.assoc,affineFieldBaseChangeIso_snd,fieldBaseChangeMap_comp_snd]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Algebra.TensorProduct.map (AlgHom.id Ω Ω) h).commutes))
end Affine

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
    {R : Type} [CommRing R] [Algebra E R] (r s : R)
    [Algebra E (Alg k)] (hj : ∀ z : E, algebraMap E (Alg k) z = j z)
local notation "Ω" => Alg k
local notation "U" => deckPairRing k r s
local notation "W" => affineDeckTwistRing j g D r s
local notation "v" T:arg => affineFieldBaseChangeIso E Ω T
local notation "obj" T:arg => Over.mk (Spec.algebraMap E T)
local notation "χ" => Scheme.Spec.mapIso (arithmeticTwistComparison j g D r s hj).toRingEquiv.toCommRingCatIso.op
local notation "δ" => Spec.map (CommRingCat.ofHom (inverseDeckTranslation (E := E) g r s).toRingHom)
def fieldBaseChangeTwistComparison : fieldBaseChange (obj W) Ω ≅ fieldBaseChange (obj U) Ω :=
  (v W).symm ≪≫ (χ) ≪≫ (v U)

local notation "c" => fieldBaseChangeTwistComparison j g D r s hj
local notation "π" A:arg => fieldBaseChangeMap (arithmeticCoverProjection E A R) Ω

theorem fieldBaseChangeTwistComparison_over : (c).hom ≫ (π U) = (π W) := by
  apply (cancel_epi (v W).hom).mp
  simp only [fieldBaseChangeTwistComparison,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← affineFieldBaseChangeIso_projection,← affineFieldBaseChangeIso_projection,← Category.assoc]
  exact congrArg (· ≫ (v R).hom) (arithmeticTwist_geometricOver j g D r s hj)

variable (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "F" T:arg => geometricFrobeniusBaseChange (obj T) Ω p e card
local notation "F₀" T:arg => baseChangedGeometricFrobenius (affineGeometricSquare E Ω T) p e card

theorem fieldBaseChangeTwistComparison_frobenius :
    (F W) ≫ (c).hom = (c).hom ≫ (F U) ≫ (v U).inv ≫ (δ) ≫ (v U).hom := by
  apply (cancel_epi (v W).hom).mp
  simp only [fieldBaseChangeTwistComparison,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc (v W).hom,← affineFieldBaseChangeIso_frobenius,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc (v U).hom,← affineFieldBaseChangeIso_frobenius,Category.assoc,Iso.hom_inv_id_assoc]
  have eq : (F₀ W) ≫ (χ).hom = (χ).hom ≫ (F₀ U) ≫ (δ) := by
    change (F₀ W) ≫ Spec.map (CommRingCat.ofHom (arithmeticTwistComparison j g D r s hj).toRingHom) = _
    exact arithmeticTwist_geometricFrobenius j g D r s hj p e card
  simpa only [Category.assoc] using congrArg (· ≫ (v U).hom) eq

section ArithmeticDeck
variable [Algebra k R] [IsScalarTower k E R] [IsScalarTower k E (Alg k)]
variable (t : PhaseDeck k) (Dₜ : DeckTwistCoordinates j (phaseDeckCoordinates k t))
local notation "Wₜ" => affineDeckTwistRing j (phaseDeckCoordinates k t) Dₜ r s
local notation "cₜ" => fieldBaseChangeTwistComparison j (phaseDeckCoordinates k t) Dₜ r s hj
local notation "act" => ((arithmeticDeckAction r s t).restrictScalars E)
local notation "dₜ" => Spec.map (CommRingCat.ofHom (inverseDeckTranslation (E := E) (phaseDeckCoordinates k t) r s).toRingHom)

/-- The correction in canonical coordinates is the base change of the
arithmetic deck operator that acts on the compact cohomology tower. -/
theorem fieldBaseChangeTwistComparison_arithmeticDeck :
    (F Wₜ) ≫ (cₜ).hom = (cₜ).hom ≫ (F U) ≫ fieldBaseChangeMap (arithmeticAffineEnd E (U) (act)) Ω := by
  have actEq : (dₜ) ≫ (v U).hom = (v U).hom ≫ fieldBaseChangeMap (arithmeticAffineEnd E (U) (act)) Ω := by
    have eq := affineFieldBaseChangeIso_end E Ω (U) (act)
    rw [arithmeticDeckAction_baseChange] at eq
    exact eq
  rw [fieldBaseChangeTwistComparison_frobenius,actEq,Iso.inv_hom_id_assoc]
end ArithmeticDeck

end DimensionGrowth.Deligne
