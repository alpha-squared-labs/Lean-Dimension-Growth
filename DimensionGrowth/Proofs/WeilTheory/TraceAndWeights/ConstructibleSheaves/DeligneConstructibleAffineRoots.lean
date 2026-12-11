/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleAffineSpectrum
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksLocalSpectrum

/-! Read the arithmetic affine characteristic polynomial as the native
multiset of roots of the canonical Stacks coefficient tower. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F Ω A : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F] [NeZero (2:F)]
    [Field Ω] [Algebra F Ω] [closure : IsAlgClosure F Ω]
    [CommRing A] [Nontrivial A] [Algebra k A] [Algebra F A] [Algebra.FiniteType F A]
    (r s : A) (unit : IsUnit s) (two : IsUnit (2:A)) (odd : ringChar k ≠ 2)
    (J : CompactificationOf (Over.mk (Spec.algebraMap F A)))
    (p a : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F = p^a) (hp : 2 ≠ p)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)
local notation "f" => Spec.algebraMap F A
local notation "et" => (KummerSign.cover_finiteEtale s unit two).1
local notation "T" => signedTower (k := k) r s (et)
local notation "lift" => sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Integral k))
local notation "hc" => compactSupportSheafCohomology (Integral k) (f) J Ω (i:ℤ)
local notation "D" => affineUnitDeckOperators k F r s unit p a card hp (ι.comp (algebraMap ℚ_[2] Coeff))
include odd closure in
theorem affineSignedStacksFrobenius_roots :
    ∃ _ : Module.Finite Coeff ((stacksCharacterLimit ι ψ).obj (((T) ⋙ (lift)) ⋙ (hc))),
      (D).signedSpectrum ψ i = stacksTowerRoots ι ψ (Ω := Ω) (f) J p a card ((T) ⋙ (lift)) (i:ℤ) := by
  obtain ⟨fin,h⟩ := affineSignedStacksFrobenius_charpoly (Ω := Ω) r s unit two odd J p a card hp ι ψ i
  exact ⟨fin,congrArg Polynomial.roots h.symm⟩
end DimensionGrowth.Deligne
