/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleAffineRoots
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryPowers

/-! The numerical spectrum used to evaluate polynomial-chart points is
exactly the Stacks spectrum in the original embedding, in every degree. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F Ω : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F] [NeZero (2:F)]
    [Field Ω] [Algebra F Ω] [closure : IsAlgClosure F Ω] {n : ℕ} (I : Ideal (Poly F n)) (P Q : Poly F n)
    [Nontrivial (Localization.Away (Ideal.Quotient.mk I Q))]
local notation "R₀" => Localization.Away (Ideal.Quotient.mk I Q)
local notation "v" => principalPolynomialClass I Q
local notation "f" => Spec.algebraMap F (R₀)
variable (J : CompactificationOf (Over.mk (Spec.algebraMap F (Localization.Away (Ideal.Quotient.mk I Q)))))
    (p a : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F=p^a) (hp : 2≠p) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)
local notation "unit" => polynomialUnitClass I Q
omit [Fintype F] [Nontrivial (Localization.Away (Ideal.Quotient.mk I Q))] in
theorem polynomialTwoUnit : IsUnit (2:R₀) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2:F))).map (algebraMap F (R₀))
local notation "two" => polynomialTwoUnit I Q
local notation "et" => (KummerSign.cover_finiteEtale ((v) Q) (unit) (two)).1
local notation "T" => signedTower (k := k) ((v) P) ((v) Q) (et)
local notation "lift" => sheafCompose (Spec (.of (R₀))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Integral k))
local notation "sp" => stacksCharacterLimit ι ψ
local notation "hc" => compactSupportSheafCohomology (Integral k) (f) J Ω (i:ℤ)
local notation "emb" => ι.comp (algebraMap ℚ_[2] Coeff)

include closure in
theorem polynomialUnitSpectrum_stacks :
    letI := ((algebraMap F (R₀)).comp (algebraMap k F)).toAlgebra
    ∃ _ : Module.Finite Coeff ((sp).obj (((T) ⋙ (lift)) ⋙ (hc))),
      polynomialUnitSpectrum I P Q p a card hp (emb) ψ i = stacksTowerRoots ι ψ (Ω := Ω) (f) J p a card ((T) ⋙ (lift)) (i:ℤ) := by
  let := ((algebraMap F (R₀)).comp (algebraMap k F)).toAlgebra
  let : Algebra.FiniteType F (R₀) := Algebra.FiniteType.trans (S := Poly F n ⧸ I) inferInstance inferInstance
  have odd : ringChar k ≠ 2 := by rw [Algebra.ringChar_eq k F,ringChar.eq F p]; exact hp.symm
  obtain ⟨fin,roots⟩ := affineSignedStacksFrobenius_roots (k := k) (F := F) (A := R₀) (Ω := Ω) ((v) P) ((v) Q) (unit) (two) odd J p a card hp ι ψ i
  refine ⟨fin,?_⟩
  rw [polynomialUnitSpectrum,dite_eq_left (inferInstance : Nontrivial (R₀))]
  exact roots
end DimensionGrowth.Deligne
