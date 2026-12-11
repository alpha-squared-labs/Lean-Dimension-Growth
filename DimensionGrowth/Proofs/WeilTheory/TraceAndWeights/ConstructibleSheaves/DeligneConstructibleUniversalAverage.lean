/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUniversalSheets

/-! The universal character projector is the integral average of actual
sheet translations, at every precision on the arithmetic scheme. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
private theorem restrictCoeff_scalar {R B : Type} [CommRing R] [CommRing B]
    (X : Scheme.{0}) (q : R →+* B) {F G : ModSheaf X B} (z : R) (a : F ⟶ G) :
    (restrictCoeff X q).map (q z • a) = z • (restrictCoeff X q).map a := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A) (odd : ringChar k ≠ 2)
local notation "X" => Spec (.of A)
local notation "Λ₀" => Integral k
local notation "q" n:arg => modPow k n
local notation "res" n:arg => restrictCoeff (X) (q n)
local notation "sh" n:arg => presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} (Level k n))
local notation "et" => (finiteEtale_fibre k A r).1
local notation "V" => siteObject k r (et)
local notation "d" z:arg => siteDeck k r (et) z
local notation "p" => universalCharacterTowerRetract (k := k) r odd
local notation "χ" => universal k ℤ_[2]
local notation "c" n:arg => level_card_isUnit (k := k) n odd
local notation "e" => universalPermutationValuesIso (k := k) r
local notation "T" => EndpointOrthogonality.regularCoefficientDiagram k
local notation "τ" z:arg => Functor.whiskerLeft (T) (permutationValueDeck (Λ := Λ₀) (V) (d z))

theorem universalProjector_card (n : ℕ) :
    (Fintype.card k : Λ₀) • ((p).r ≫ (p).i).app ⟨n⟩ =
      ∑ z : k, (χ z) • (res n).map ((sh n).map ((freeSections (Level k n) (X)).map (d z))) := by
  let N := normEnd r (et) (universal k (ZMod (2^n)))
  let u := (c n).unit
  let shₙ := sh n
  have h : (q n) (Fintype.card k : Λ₀) = (u : Level k n) := by rw [map_natCast]; exact (c n).unit_spec.symm
  rw [universalCharacterTowerRetract_projector,← restrictCoeff_scalar]
  change (res n).map ((q n) (Fintype.card k : Λ₀) • shₙ.map ((↑u⁻¹ : Level k n) • N)) = _
  rw [h,← shₙ.map_smul,smul_smul,u.mul_inv,one_smul]
  change (res n).map (shₙ.map (∑ z : k, universal k (ZMod (2^n)) z • (freeSections (Level k n) (X)).map (d z))) = _
  have value (z : k) : universal k (ZMod (2^n)) z = (q n) ((χ) z) := (change_universal k (PadicInt.toZModPow n) z).symm
  simp only [value,Functor.map_sum,Functor.map_smul,restrictCoeff_scalar]
  rfl

/-- The common integral diagram intertwines the normalized additive
inclusion and transfer with the weighted translations on its sheets. -/
theorem universalTranslationAverage_intertwines :
    (∑ z : k, (χ z) • (τ z)) ≫ (e).hom = (e).hom ≫ ((Fintype.card k : Λ₀) • ((p).r ≫ (p).i)) := by
  apply NatTrans.ext
  funext j
  let n := j.unop
  let v := (permutationValueResidueIso (V) (q n)).hom
  change (∑ z : k, (χ z) • (τ z)).app j ≫ v = v ≫ ((Fintype.card k : Λ₀) • ((p).r ≫ (p).i).app ⟨n⟩)
  rw [universalProjector_card]
  simp only [NatTrans.app_sum,NatTrans.app_smul,Preadditive.sum_comp,Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul]
  apply Finset.sum_congr rfl
  intro z _
  exact congrArg ((χ z) • ·) (permutationValueResidueIso_deck (V) (q n) (d z))

end DimensionGrowth.Deligne
