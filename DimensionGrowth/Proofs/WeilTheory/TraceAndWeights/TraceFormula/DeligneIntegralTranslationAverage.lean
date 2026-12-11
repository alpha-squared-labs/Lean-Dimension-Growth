/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DelignePositivePermutationCoefficients

/-! The integral additive projector and the average of translations on the
positive permutation tower agree before taking compact cohomology. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Deligne
open BettiPhaseGraph ArtinSchreierTwist EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

private theorem restrictCoeff_map_scalar {R B : Type} [CommRing R] [CommRing B]
    (X : Scheme.{0}) (q : R →+* B) {F G : ModSheaf X B} (z : R) (a : F ⟶ G) :
    (restrictCoeff X q).map (q z • a) = z • (restrictCoeff X q).map a := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A]
    (r : A) (odd : ringChar k ≠ 2)
local notation "X" => Spec (.of A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "q" n:arg => Ideal.Quotient.mk (Ideal.span ({(2 : O)} : Set (O)) ^ n)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ n
local notation "res" n:arg => restrictCoeff (X) (q n)
local notation "sh" n:arg => presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} (Rₙ n))
local notation "et" => (finiteEtale_fibre L A r).1
local notation "V" => siteObject L r (et)
local notation "d" z:arg => siteDeck L r (et) z
local notation "P" => orderPermutationDiagram ι ψ L r
local notation "p" => orderCharacterTowerRetract ι ψ L r odd
local notation "χ" => integralTraceCharacter ι ψ L
local notation "c" n:arg => orderTraceLevel_cardUnit ι ψ L n odd
local notation "e" => positivePermutationValuesIso ι ψ L r
local notation "t" => positiveOrderQuotients ι ψ
local notation "τ" z:arg => Functor.whiskerLeft (t) (permutationValueDeck (Λ := (O)) (V) (d z))

/-- Multiplying by the field cardinality eliminates the normalizing unit
at every finite quotient and leaves the original integral character values. -/
theorem orderCharacterProjector_card (n : ℕ) :
    (Fintype.card L : O) • ((p).r ≫ (p).i).app ⟨n⟩ =
      ∑ z : L, (χ z) • (res n).map ((sh n).map ((freeSections (Rₙ n) (X)).map (d z))) := by
  let N := normEnd r (et) (orderTraceCharacterLevel ι ψ L n)
  let u := (c n).unit
  let shₙ := sh n
  have h : (q n) (Fintype.card L : O) = (u : Rₙ n) := by rw [map_natCast]; exact (c n).unit_spec.symm
  rw [orderCharacterTower_projector,← restrictCoeff_map_scalar]
  change (res n).map ((q n) (Fintype.card L : O) • shₙ.map ((↑u⁻¹ : Rₙ n) • N)) = _
  rw [h,← shₙ.map_smul,smul_smul,u.mul_inv,one_smul]
  change (res n).map (shₙ.map (∑ z : L, (q n) ((χ) z) • (freeSections (Rₙ n) (X)).map (d z))) = _
  simp only [Functor.map_sum,Functor.map_smul,restrictCoeff_map_scalar]
  rfl

/-- The isomorphism from the module-valued sheets transports the full
integral additive character sum, with compatible transition maps. -/
theorem positiveTranslationAverage_intertwines :
    (∑ z : L, (χ z) • (τ z)) ≫ (e).hom =
      (e).hom ≫ ((Fintype.card L : O) • Functor.whiskerLeft positivePrecision ((p).r ≫ (p).i)) := by
  apply NatTrans.ext
  funext j
  let n := j.unop + 1
  let E := (permutationValueResidueIso (V) (q n)).hom
  change (∑ z : L, (χ z) • (τ z)).app j ≫ E =
    E ≫ ((Fintype.card L : O) • ((p).r ≫ (p).i).app ⟨n⟩)
  rw [orderCharacterProjector_card]
  simp only [NatTrans.app_sum,NatTrans.app_smul,Preadditive.sum_comp,Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul]
  apply Finset.sum_congr rfl
  intro z _
  exact congrArg ((χ z) • ·) (permutationValueResidueIso_deck (V) (q n) (d z))

end DimensionGrowth.Deligne
