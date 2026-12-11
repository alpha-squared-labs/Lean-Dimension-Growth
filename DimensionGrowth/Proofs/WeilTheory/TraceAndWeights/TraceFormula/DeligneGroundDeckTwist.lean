/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckClosureTransport

/-! The translated Frobenius in the algebraic closure of the finite
extension used for the arithmetic trace and weight theorems. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] (j : E →ₐ[k] Alg k) (t : PhaseDeck k) (D : DeckTwistCoordinates j (phaseDeckCoordinates k t))
    {R : Type} [CommRing R] [Algebra E R] [Algebra k R] [IsScalarTower k E R] (r s : R)
    [Algebra E (Alg k)] [IsScalarTower k E (Alg k)] (hj : ∀ z : E, algebraMap E (Alg k) z = j z)
    (J : CompactificationOf (Over.mk (Spec.algebraMap E R))) (ℓ : ℕ) [Fact ℓ.Prime] (σ : Alg E ≃ₐ[E] Alg k)
local notation "Λ" => ℤ_[ℓ]
local notation "T" => EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "r₁" => r - algebraMap E R D.offset
local notation "s₁" => algebraMap E R D.scale⁻¹ * s
local notation "f₀" => Spec.algebraMap E R
local notation "sh" a:arg b:arg => locallyConstantCoefficient (Λ) (Spec (.of (deckPairRing k a b))) ⋙
  etaleModuleDirectImage.{0,0} (Λ) (Spec.algebraMap R (deckPairRing k a b))
local notation "H" n:arg => compactSupportSheafCohomology (Λ) (f₀) J (Alg E) n
local notation "Lin" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) ⥤ _) ⋙
  ModuleCat.extendScalars.{0,0,1} (algebraMap (Λ) ℚ_[ℓ])
local notation "V" a:arg b:arg n:arg => (Lin).obj ((T) ⋙ (sh a b) ⋙ (H n))
local notation "u" a:arg b:arg n:arg => deckClosureRationalIso (k := k) a b J ℓ n σ
local notation "v" n:arg => arithmeticTwistRationalIso j t D r s hj J ℓ n

def arithmeticGroundTwistIso (n : ℤ) : (V (r₁) (s₁) n) ≅ (V r s n) :=
  (u (r₁) (s₁) n).symm ≪≫ (v n) ≪≫ (u r s n)

private theorem transportEndPair {C : Type*} [Category* C] {A B A' B' : C}
    (iA : A ≅ A') (h : A ≅ B) (iB : B ≅ B') (f : A ⟶ A) (f' : A' ⟶ A')
    (g d : B ⟶ B) (g' d' : B' ⟶ B') (a : f ≫ iA.hom = iA.hom ≫ f')
    (b : g ≫ iB.hom = iB.hom ≫ g') (c : d ≫ iB.hom = iB.hom ≫ d')
    (eq : f ≫ h.hom = h.hom ≫ g ≫ d) :
    let m := (iA.symm ≪≫ h ≪≫ iB).hom
    f' ≫ m = m ≫ g' ≫ d' := by
  apply (cancel_epi iA.hom).mp
  change iA.hom ≫ f' ≫ iA.inv ≫ h.hom ≫ iB.hom =
    iA.hom ≫ (iA.inv ≫ h.hom ≫ iB.hom) ≫ g' ≫ d'
  rw [← Category.assoc iA.hom f',← a]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc f,eq]
  simp only [Category.assoc,c,← Category.assoc g,b,Category.assoc]

variable (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "F" a:arg b:arg n:arg => (Lin).map (arithmeticDeckTowerFrobenius (k := k) a b J (Alg E) ℓ n p e card)
local notation "deck" n:arg => (arithmeticDeckRationalAction r s J (Alg E) ℓ n t).asHom

theorem arithmeticGroundTwistIso_frobenius (n : ℕ) :
    let m := (arithmeticGroundTwistIso j t D r s hj J ℓ σ n).hom
    (F (r₁) (s₁) n) ≫ m = m ≫ (F r s n) ≫ (deck n) :=
  transportEndPair (u (r₁) (s₁) n) (v n) (u r s n) _ _ _ _ _ _
    (deckClosureRationalIso_frobenius (k := k) (r₁) (s₁) J ℓ n σ p e card)
    (deckClosureRationalIso_frobenius (k := k) r s J ℓ n σ p e card)
    (deckClosureRationalIso_deck r s J ℓ n σ t)
    (arithmeticTwistRationalIso_frobenius j t D r s hj J ℓ p e card n)

end DimensionGrowth.Deligne
