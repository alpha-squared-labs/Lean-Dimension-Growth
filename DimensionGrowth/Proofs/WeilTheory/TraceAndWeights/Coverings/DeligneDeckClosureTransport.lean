/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckAdicFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AlgebraicClosureIndependence

/-! Field isomorphisms identify both the rational compact Frobenius and
the arithmetic deck action on the same cover-function tower. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    {R : Type} [CommRing R] [Algebra k R] [Algebra E R] (r s : R)
    (J : CompactificationOf (Over.mk (Spec.algebraMap E R))) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)
    {K L : Type} [Field K] [Field L] [Algebra E K] [Algebra E L] (σ : K ≃ₐ[E] L)
local notation "Λ" => ℤ_[ℓ]
local notation "T" => EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "f₀" => Spec.algebraMap E R
local notation "S" => locallyConstantCoefficient (Λ) (Spec (.of (deckPairRing k r s))) ⋙
  etaleModuleDirectImage.{0,0} (Λ) (Spec.algebraMap R (deckPairRing k r s))
local notation "H" Ω:arg => compactSupportSheafCohomology (Λ) (f₀) J Ω i
local notation "U" Ω:arg => (T) ⋙ (S) ⋙ (H Ω)
local notation "e₀" => compactSupportSheafCohomologyAlgEquivIso (Λ) (f₀) J σ i
local notation "Lin" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) ⥤ _) ⋙
  ModuleCat.extendScalars.{0,0,1} (algebraMap (Λ) ℚ_[ℓ])

def deckClosureTowerIso : (U L) ≅ (U K) :=
  Functor.isoWhiskerLeft (T) (Functor.isoWhiskerLeft (S) (e₀))

local notation "cmp" => deckClosureTowerIso r s J ℓ i σ
local notation "deck" Ω:arg t:arg => (arithmeticDeckTowerAction r s J Ω ℓ i t).asHom

omit [Fintype E] in
theorem deckClosureTowerIso_deck (t : PhaseDeck k) :
    (deck L t) ≫ (cmp).hom = (cmp).hom ≫ (deck K t) := by
  apply NatTrans.ext
  funext n
  exact (e₀).hom.naturality (arithmeticDeckSheafAction r s (Λ) ((T).obj n) t).asHom

variable (p a : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^a)
local notation "Fr" Ω:arg => arithmeticDeckTowerFrobenius (k := k) r s J Ω ℓ i p a card

omit [Field k] [Algebra k R] in
theorem deckClosureTowerIso_frobenius :
    (Fr L) ≫ (cmp).hom = (cmp).hom ≫ (Fr K) := by
  apply NatTrans.ext
  funext n
  exact congrArg (fun v ↦ NatTrans.app v ((S).obj ((T).obj n)))
    (compactSupportSheafCohomologyAlgEquivIso_hom_frobenius (Λ) (f₀) J σ p a card i)

def deckClosureRationalIso : (Lin).obj (U L) ≅ (Lin).obj (U K) := (Lin).mapIso (cmp)

local notation "c" => (deckClosureRationalIso r s J ℓ i σ).hom

omit [Fintype E] in
theorem deckClosureRationalIso_deck (t : PhaseDeck k) :
    (arithmeticDeckRationalAction r s J L ℓ i t).asHom ≫ (c) =
      (c) ≫ (arithmeticDeckRationalAction r s J K ℓ i t).asHom :=
  ((Lin).map_comp _ _).symm.trans ((congrArg (Lin).map (deckClosureTowerIso_deck r s J ℓ i σ t)).trans ((Lin).map_comp _ _))

omit [Field k] [Algebra k R] in
theorem deckClosureRationalIso_frobenius : (Lin).map (Fr L) ≫ (c) = (c) ≫ (Lin).map (Fr K) :=
  ((Lin).map_comp _ _).symm.trans ((congrArg (Lin).map (deckClosureTowerIso_frobenius r s J ℓ i σ p a card)).trans ((Lin).map_comp _ _))

end DimensionGrowth.Deligne
