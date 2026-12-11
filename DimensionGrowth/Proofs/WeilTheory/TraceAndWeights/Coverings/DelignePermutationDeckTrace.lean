/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckRationalTrace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitDeckOperators

/-! Traces of the original arithmetic permutation system, its deck action,
and the corresponding rational compact cover functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k R E : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] (r s : R)
    [Field E] [Fintype E] [Algebra E R]
local notation "B" => unitDeckSite k r s
local notation "X₀" => unitDeckSource k r s
local notation "Y₀" => unitDeckTarget k r s
local notation "π" => unitDeckProjection k r s
local notation "f" => Spec.algebraMap E R
variable [AlgebraicGeometry.IsNoetherian (unitDeckSource k r s).obj] [AlgebraicGeometry.IsNoetherian (unitDeckTarget k r s).obj]
    [IsFinite ((unitDeckSite k r s).inclusion.map (unitDeckProjection k r s))]
    [Etale ((unitDeckSite k r s).inclusion.map (unitDeckProjection k r s))]
    [LocallyOfFiniteType (Spec.algebraMap E R)] (j : CompactificationOf (Over.mk (Spec.algebraMap E R)))
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ)
local notation "F" => coverPermutationSystem (π)
local notation "V" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology (B) (Y₀) 2 (f) j (Alg E) (F) i
local notation "Fr" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (B) (Y₀) 2 (f) j (Alg E) p e card (F) i
local notation "C" i:arg => coverFunctionRationalIso (π) (f) j (Alg E) i

local notation "Lin" => rationalLim.{1} (ℓ := 2)
local notation "frob" i:arg => (Lin).map (arithmeticDeckTowerFrobenius (k := k) r s j (Alg E) 2 i p e card)
local notation "A" i:arg t:arg => (arithmeticDeckRationalAction r s j (Alg E) 2 i t).asHom
local notation "D" => unitDeckOperators (k := k) r s j p e card hp ι

omit [Field k] [Algebra k R] [LocallyOfFiniteType (f)] in
private theorem unitCoverTrace (i : ℤ) :
    arithmeticCoverTrace (k := k) r s j 2 p e card i = LinearMap.trace ℚ_[2] _ (Fr i).hom :=
  trace_of_intertwiningIso (C i) _ _ (coverFunctionRationalIso_frobenius (π) (f) j (Alg E) i p e card)

omit [Field k] [Algebra k R] in
/-- The ordinary arithmetic permutation polynomial counts all characteristic
roots, with the same trace as the rational cover functions. -/
theorem unitCoverPolynomial_sum (i : ℤ) :
    ((arithmeticCompactPolynomial (B) (Y₀) (f) j p e card hp ι (F) i).roots).sum =
      ι (arithmeticCoverTrace (k := k) r s j 2 p e card i) := by
  let := arithmeticCompact_finite (B) (Y₀) (f) j p e card hp (F) i
  rw [unitCoverTrace (k := k) r s j p e card i,← Marmon.complexFrobenius_trace]
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),Marmon.complexFrobenius_charpoly]
  rfl

/-- The arithmetic deck action on the complex operators is the transport of
the very same rational action on the cover functions. -/
theorem unitDeckOperators_translatedTrace (i : ℕ) (t : PhaseDeck k) :
    LinearMap.trace ℂ _ ((D).action i t ∘ₗ (D).frobenius i) =
      ι (arithmeticTranslatedTrace r s j 2 p e card t i) := by
  let := arithmeticCompact_finite (B) (Y₀) (f) j p e card hp (F) (i : ℤ)
  let a := unitCompactAction (k := k) r s j (i : ℤ) t
  let φ := complexCompactEnd ι (V (i : ℤ))
  change LinearMap.trace ℂ _ (φ a * φ (CategoryTheory.End.of (Fr (i : ℤ)))) = _
  rw [← map_mul]
  change LinearMap.trace ℂ _ (Marmon.complexFrobenius ι ((Fr (i : ℤ)) ≫ a.asHom)) = _
  rw [Marmon.complexFrobenius_trace]
  apply congrArg ι
  symm
  apply trace_of_intertwiningIso (C (i : ℤ))
  have square := coverFunctionRationalIso_frobenius (π) (f) j (Alg E) (i : ℤ) p e card
  change (frob (i : ℤ)) ≫ (C (i : ℤ)).hom = (C (i : ℤ)).hom ≫ (Fr (i : ℤ)) at square
  have deckSquare : (A (i : ℤ) t) ≫ (C (i : ℤ)).hom = (C (i : ℤ)).hom ≫ a.asHom := by
    change _ = (C (i : ℤ)).hom ≫ (C (i : ℤ)).inv ≫ _ ≫ _
    rw [Iso.hom_inv_id_assoc]
    rfl
  change ((frob (i : ℤ)) ≫ (A (i : ℤ) t)) ≫ _ = _ ≫ (Fr (i : ℤ)) ≫ _
  rw [Category.assoc,deckSquare,← Category.assoc,square,Category.assoc]

end DimensionGrowth.Deligne
