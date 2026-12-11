/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckClosureTransport
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzAdicTraitFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCompactificationIsoNaturality

/-! Independence of the choice of compactification for the deck action
on the actual tower of coefficient functions of the two-root cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    {R : Type} [CommRing R] [Algebra k R] [Algebra E R] (r s : R)
    [LocallyOfFiniteType (Spec.algebraMap E R)]
    (J J' : CompactificationOf (Over.mk (Spec.algebraMap E R)))
    (Ω : Type) [Field Ω] [Algebra E Ω] (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)
local notation "Λ" => ℤ_[ℓ]
local notation "T" => EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "S" => locallyConstantCoefficient (Λ) (Spec (.of (deckPairRing k r s))) ⋙
  etaleModuleDirectImage.{0,0} (Λ) (Spec.algebraMap R (deckPairRing k r s))
local notation "G" n:arg => (S).obj ((T).obj n)
local notation "f" => Spec.algebraMap E R
local notation "H" j:arg => compactSupportSheafCohomology (Λ) (f) j Ω i
local notation "U" j:arg => (T) ⋙ (S) ⋙ (H j)
local notation "Lin" => rationalLim.{1} (ℓ := ℓ)
local notation "prec" n:arg => ℓ ^ (Opposite.unop n + 1)
omit [Field k] [Algebra k R] in
theorem deckCoefficient_annihilator (n : ℕᵒᵖ) : prec n • 𝟙 (G n) = 0 := by
  let Y : Scheme.{0} := Spec (.of (deckPairRing k r s))
  let : (locallyConstantCoefficient (Λ) Y).Additive := by
    constructor
    intro M N u v
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    rfl
  let D := ModuleCat.uliftFunctor.{1,0} (Λ) ⋙ locallyConstantCoefficient (Λ) Y ⋙
    etaleModuleDirectImage.{0,0} (Λ) (Spec.algebraMap R (deckPairRing k r s))
  change prec n • 𝟙 (D.obj ((EtaleSpecialization.coefficientTower ℓ).obj n)) = 0
  rw [← D.map_id, ← D.map_nsmul, EtaleSpecialization.coefficientTower_annihilator ℓ n.unop, D.map_zero]

local notation "ann" n:arg => deckCoefficient_annihilator (k := k) r s ℓ n
local notation "pos" n:arg => pow_pos (Fact.out : ℓ.Prime).pos (Opposite.unop n + 1)

/-- The isomorphism uses the actual coefficient reductions at all precisions. -/
def deckCompactificationTowerIso : (U J) ≅ (U J') :=
  NatIso.ofComponents (fun n ↦ compactSupportSheafCohomologyCompactificationIso
      (Λ) (f) Ω J J' (G n) (prec n) (pos n) (ann n) i) fun {a b} g ↦
    compactSupportSheafCohomologyCompactificationIso_hom_naturality (Λ) (f) Ω J J'
      ((S).map ((T).map g)) _ (pos a) (ann a) _ (pos b) (ann b) i

local notation "cmp" => deckCompactificationTowerIso (k := k) r s J J' Ω ℓ i
local notation "deck" j:arg t:arg => (arithmeticDeckTowerAction r s j Ω ℓ i t).asHom

omit [Fintype E] in
theorem deckCompactificationTowerIso_deck (t : PhaseDeck k) :
    (deck J t) ≫ (cmp).hom = (cmp).hom ≫ (deck J' t) := by
  apply NatTrans.ext
  funext n
  exact compactSupportSheafCohomologyCompactificationIso_hom_naturality (Λ) (f) Ω J J'
    (arithmeticDeckSheafAction r s (Λ) ((T).obj n) t).asHom _ (pos n) (ann n) _ (pos n) (ann n) i

variable (p a : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^a)
local notation "Fr" j:arg => arithmeticDeckTowerFrobenius (k := k) r s j Ω ℓ i p a card

omit [Field k] [Algebra k R] in
theorem deckCompactificationTowerIso_frobenius :
    (Fr J) ≫ (cmp).hom = (cmp).hom ≫ (Fr J') := by
  apply NatTrans.ext
  funext n
  exact compactSupportSheafCohomologyCompactificationIso_hom_frobenius (Λ) (f) Ω J J' p a card
    (G n) _ (pos n) (ann n) i

def deckCompactificationRationalIso : (Lin).obj (U J) ≅ (Lin).obj (U J') :=
  (Lin).mapIso (cmp)

local notation "c" => (deckCompactificationRationalIso (k := k) r s J J' Ω ℓ i).hom

omit [Fintype E] in
theorem deckCompactificationRationalIso_deck (t : PhaseDeck k) :
    (arithmeticDeckRationalAction r s J Ω ℓ i t).asHom ≫ (c) =
      (c) ≫ (arithmeticDeckRationalAction r s J' Ω ℓ i t).asHom := by
  exact ((Lin).map_comp _ _).symm.trans
    ((congrArg (Lin).map (deckCompactificationTowerIso_deck r s J J' Ω ℓ i t)).trans ((Lin).map_comp _ _))

omit [Field k] [Algebra k R] in
theorem deckCompactificationRationalIso_frobenius :
    (Lin).map (Fr J) ≫ (c) = (c) ≫ (Lin).map (Fr J') := by
  exact ((Lin).map_comp _ _).symm.trans
    ((congrArg (Lin).map (deckCompactificationTowerIso_frobenius (k := k) r s J J' Ω ℓ i p a card)).trans
      ((Lin).map_comp _ _))

end DimensionGrowth.Deligne
