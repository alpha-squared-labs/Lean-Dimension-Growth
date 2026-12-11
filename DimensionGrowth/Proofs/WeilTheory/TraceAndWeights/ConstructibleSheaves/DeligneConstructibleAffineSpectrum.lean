/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleClosureFrobenius
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleDeckAverage
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStackCoordinates
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleProjectorSpectrum

/-! Exact characteristic polynomial of the genuine Stacks signed
Frobenius on an arbitrary nonempty affine unit chart. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F Ω A : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F] [NeZero (2:F)]
    [Field Ω] [Algebra F Ω] [closure : IsAlgClosure F Ω]
    [CommRing A] [Nontrivial A] [Algebra k A] [Algebra F A] [Algebra.FiniteType F A]
    (r s : A) (unit : IsUnit s) (two : IsUnit (2:A)) (odd : ringChar k ≠ 2)
    (J : CompactificationOf (Over.mk (Spec.algebraMap F A)))
    (p a : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F=p^a) (hp : 2 ≠ p)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)
local notation "f" => Spec.algebraMap F A
local notation "et₂" => (KummerSign.cover_finiteEtale s unit two).1
local notation "Q" => KummerSign.permutationSheaf s (et₂) (Integral k)
local notation "T" => universalPermutationTower (k := k) r ⋙ tensorCoefficientRight (Q)
local notation "S₁" => signedTower (k := k) r s (et₂)
local notation "H" => stacksTowerRealization (Ω := Ω) (f) J (i : ℤ) ι ψ
local notation "w" => stacksTowerFrobenius (Ω := Ω) (f) J (i : ℤ) ι ψ p a card
local notation "D" => affineUnitDeckOperators k F r s unit p a card hp (ι.comp (algebraMap ℚ_[2] Coeff))
local notation "sr" => jointPermutationRetract r s (et₂) odd (H)

include odd closure in
/-- Equality in every degree includes the multiplicities of all roots and
therefore supplies traces of every power over the same residue field. -/
theorem affineSignedStacksFrobenius_charpoly :
    ∃ _ : Module.Finite Coeff ((H).obj (S₁)), (((w).app (S₁)).hom.charpoly.map ι) = ((D).signedFrobenius ψ i).charpoly := by
  obtain ⟨fin,_⟩ := affineSignedStacksFrobenius_weights_of_closure (Ω := Ω) (k := k) (d := (i : ℤ))
    (ι := ι) (ψ := ψ) (p := p) (q := a) (card := card) (r := r) (s := s) (unit := unit) (two := two) (odd := odd) (C := J) (hp := hp)
  refine ⟨fin,?_⟩
  obtain ⟨e,deck,fr⟩ := affineStacksDeck_coordinates (Ω := Ω) r s unit two J p a card hp ι ψ i
  exact retractArithmeticCharacter_charpoly ι ψ (sr) ((w).app (S₁)) ((w).app (T))
    (jointPermutationRetract_frobenius r s (et₂) odd (H) (w)) (fun g ↦ (H).map (universalJointDeck r s unit two g)) (D) i
    (universalJointDeck_average (Ω := Ω) r s unit two (f) J (i:ℤ) ι ψ odd) e deck fr

end DimensionGrowth.Deligne
