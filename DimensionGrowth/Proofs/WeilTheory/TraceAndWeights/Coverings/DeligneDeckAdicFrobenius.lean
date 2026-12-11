/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckCompactFrobenius
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneAdicDeckCohomology

/-! The translated geometric Frobenius on rational compact cohomology
of the two arithmetic cover-function systems. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] (j : E →ₐ[k] Alg k) (t : PhaseDeck k) (D : DeckTwistCoordinates j (phaseDeckCoordinates k t))
    {R : Type} [CommRing R] [Algebra E R] [Algebra k R] [IsScalarTower k E R] (r s : R)
    [Algebra E (Alg k)] [IsScalarTower k E (Alg k)] (hj : ∀ z : E, algebraMap E (Alg k) z = j z)
    (J : CompactificationOf (Over.mk (Spec.algebraMap E R))) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Ω" => Alg k
local notation "Λ" => ℤ_[ℓ]
local notation "T" => EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "r₁" => r - algebraMap E R D.offset
local notation "s₁" => algebraMap E R D.scale⁻¹ * s
local notation "f₀" => Spec.algebraMap E R
local notation "sh" a:arg b:arg => locallyConstantCoefficient (Λ) (Spec (.of (deckPairRing k a b))) ⋙
  etaleModuleDirectImage.{0,0} (Λ) (Spec.algebraMap R (deckPairRing k a b))
local notation "H" n:arg => compactSupportSheafCohomology (Λ) (f₀) J Ω n
local notation "tower" a:arg b:arg n:arg => (T) ⋙ ((sh a b) ⋙ (H n))
local notation "Lin" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) ⥤ _) ⋙
  ModuleCat.extendScalars.{0,0,1} (algebraMap (Λ) ℚ_[ℓ])

def arithmeticTwistTowerIso (n : ℤ) : (tower (r₁) (s₁) n) ≅ (tower r s n) :=
  Functor.isoWhiskerLeft (T) (arithmeticTwistCompactNaturalIso (Λ) j t D r s hj J n)

def arithmeticTwistRationalIso (n : ℤ) : (Lin).obj (tower (r₁) (s₁) n) ≅ (Lin).obj (tower r s n) :=
  (Lin).mapIso (arithmeticTwistTowerIso j t D r s hj J ℓ n)

variable (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "F" a:arg b:arg n:arg => arithmeticDeckTowerFrobenius (k := k) a b J Ω ℓ n p e card
local notation "deck" n:arg => (arithmeticDeckTowerAction r s J Ω ℓ n t).asHom
local notation "v" n:arg => (arithmeticTwistTowerIso j t D r s hj J ℓ n).hom

theorem arithmeticTwistTowerIso_frobenius (n : ℕ) :
    (F (r₁) (s₁) n) ≫ (v n) = (v n) ≫ (F r s n) ≫ (deck n) := by
  apply NatTrans.ext
  funext m
  exact arithmeticTwistCompactLinearIso_frobenius (Λ) j t D r s hj J p e card n ((T).obj m)

/-- Rational inverse limits preserve the specific conjugacy with the
arithmetic deck action constructed from the original finite covers. -/
theorem arithmeticTwistRationalIso_frobenius (n : ℕ) :
    let comparison := (arithmeticTwistRationalIso j t D r s hj J ℓ n).hom
    (Lin).map (F (r₁) (s₁) n) ≫ comparison = comparison ≫ (Lin).map (F r s n) ≫
      (arithmeticDeckRationalAction r s J Ω ℓ n t).asHom := by
  have h := arithmeticTwistTowerIso_frobenius j t D r s hj J ℓ p e card n
  exact ((Lin).map_comp _ _).symm.trans ((congrArg (Lin).map h).trans
    (((Lin).map_comp _ _).trans (congrArg ((Lin).map (v n) ≫ ·) ((Lin).map_comp _ _))))

end DimensionGrowth.Deligne
