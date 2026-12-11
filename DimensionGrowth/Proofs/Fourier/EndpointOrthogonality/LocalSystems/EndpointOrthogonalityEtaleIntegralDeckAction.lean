/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactDerivedDeckAction

/-! Deck action after étale change of parameters on the original integral
coefficient diagram and its bounded-below derived compact image. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k]

theorem integral_card_isUnit (odd : ringChar k ≠ 2) : IsUnit (Fintype.card k : Integral k) := by
  have h : IsUnit (Fintype.card k : ℤ_[2]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two odd))).symm)
  simpa only [map_natCast] using h.map (algebraMap ℤ_[2] (Integral k))

variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
    {B S : Scheme.{0}} {f : Spec (.of A) ⟶ B} (C : TauCeti.Compactification f)
    (j : S ⟶ B) [Etale j] (fixed : RegularPhaseFixed (k := k) r C)
local notation "coeffRing" => Integral k
local notation "levels" => fourierIntegralLevelDiagram (k := k) r
local notation "restricted" a:arg => (arithmeticPullback (pullback.fst f j) (ModuleCat.{0} coeffRing)).obj ((levels).obj (op a))

include fixed in
/-- Every finite reduction, including precision zero, on
the common integral group ring has trivial deck action after relative integration. -/
theorem regularPhase_etaleIntegralHigherFixed (a d : ℕ) (z : k) :
    universal k ℤ_[2] z • 𝟙 ((chartCompactHigherImage (C.baseChange j) coeffRing d).obj (restricted a)) = 𝟙 _ := by
  let u := universal k ℤ_[2] z
  let F := levelSheaf r (finiteEtale_fibre k A r).1 a
  have small : modPow k a u • 𝟙 ((chartCompactHigherImage C (Level k a) d).obj F) = 𝟙 _ := by
    rw [show modPow k a u = universal k (ZMod (2^a)) z from change_universal k _ z]
    exact fixed a d z
  let P := arithmeticPullback j (ModuleCat.{0} coeffRing)
  have : P.Linear coeffRing := arithmeticModulePullback_linear j coeffRing
  have h := congrArg P.map (compactHigher_fixed_restrict (modPow k a) C F d u small)
  rw [Functor.map_smul,P.map_id] at h
  exact fixedScalarUnderIso ((etaleCompactHigherIso C j coeffRing d).app ((levels).obj (op a))) u h

include fixed in
/-- The deck endomorphism of the sheaf induces the identity on the relative
derived compact image, as a morphism and at every original integral level. -/
theorem regularPhase_etaleDerivedFixed (odd : ringChar k ≠ 2) (a : ℕ) (z : k) :
    (chartCompactImage (C.baseChange j) coeffRing).map
      (universal k ℤ_[2] z • 𝟙 (restricted a)) = 𝟙 _ :=
  compactImage_deck_fixed _ _ _ (integral_card_isUnit odd)
    (fun d b ↦ regularPhase_etaleIntegralHigherFixed r C j fixed a d b) z

end DimensionGrowth.EndpointOrthogonality
