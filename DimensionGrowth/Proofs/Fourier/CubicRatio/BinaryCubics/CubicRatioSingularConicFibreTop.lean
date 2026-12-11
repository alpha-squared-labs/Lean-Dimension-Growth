/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularConicTop
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderPhaseStalk
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPhasePullback
import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCompactFiniteness

/-! The geometric conic's vanishing in the small compact groups used in
proper base change and compact Leray, with the original trace character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.CubicRatio
open RatioChart RatioLeray DimensionGrowth.Fourier BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
local instance (R : Type) [CommRing R] (X : Scheme.{0}) : EnoughInjectives (EtaleModules.{0,0} R X) :=
  etaleModules_enoughInjectives.{0,0} R X
variable {k E A : Type} [Field k] [Fintype k] [Field E] [IsAlgClosed E] [CommRing A] [Algebra k A]
  [Algebra k (LaurentPolynomial E)] (U κ : E) [IsDomain (ratioTorusSource U true)] (u : U≠0)
  (odd : (2:E)≠0) (nz : κ≠0) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "S" => ratioTorusSource U true
local notation "D" => compactification U u true
local notation "R" => LaurentPolynomial E
local notation "ringIn" => algebraMap (R) (S)
local notation "Y" => Spec (.of (S))
variable (hk : ringChar k ≠ 2) (nt : ψ ≠ 1) (n : ℕ)
local notation "L" => characterOrderLevel ι ψ (n+1)
local notation "χ" => orderTraceCharacterLevel ι ψ k (n+1)
local notation "φ" b:arg => (lambda U true:S)*algebraMap E (S) b - algebraMap E (S) κ * rho U true

include odd nz hk nt in
/-- For every specialization of the original function to bλ−κρ the
degree-two compact group on the whole geometric conic vanishes. -/
theorem singularConic_fibreCharacterCompactTwo (h : A →+* (S))
    (base : ∀ x, h (algebraMap k A x) = algebraMap k (S) x) (r : A) (b : E) (spec : h r = φ b) :
    IsZero ((fourierCompactModuleFunctor (D).j (L) 2).obj
      ((arithmeticPullback (Spec.map (CommRingCat.ofHom h)) (ModuleCat.{0} (L))).obj
        (ArtinSchreierTwist.characterSheaf r (Stacks.ArtinSchreier.etale_ring k r) (χ)))) := by
  let spaces := ({(Y),Spec (.of (R))} : Set Scheme.{0})
  let B := BigEtaleSite.ofSet spaces
  have hy : B.Contains (Y) := BigEtaleSite.contains_ofSet _ (by simp [spaces])
  have hr : B.Contains (Spec (.of (R))) := BigEtaleSite.contains_ofSet _ (by simp [spaces])
  let o := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  let : Nontrivial A := h.domain_nontrivial
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  let z := φ b
  let F := ArtinSchreierTwist.characterSheaf z (Stacks.ArtinSchreier.etale_ring k z) (χ)
  let N := ((sheafCompose (Y).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (L))).obj F)
  let H := (etaleModuleGlobalSections.{0,0} (L) (D).Xbar)
  let J := (etaleModuleExtensionByZero.{0,0} (L) (D).j)
  let U₀ := (D).j
  let laur := LaurentPolynomial.T 1 * LaurentPolynomial.C b
  let w := (ringIn) (LaurentPolynomial.C (-κ)) * rho U true
  have eq : z = (ringIn) laur + w := by
    change _ = (ringIn) (_ * _) + (ringIn) (LaurentPolynomial.C (-κ)) * _
    rw [map_mul,map_neg,map_neg,neg_mul,←sub_eq_add_neg]
    change (lambda U true:S) * algebraMap E (S) b - _ =
      (lambda U true:S) * (ringIn) (LaurentPolynomial.C b) - (ringIn) (LaurentPolynomial.C κ) * _
    rw [IsScalarTower.algebraMap_apply E (R) (S) b,IsScalarTower.algebraMap_apply E (R) (S) κ]
    rfl
  have zero := singularConic_laurentCompactTwo (p:=p) U κ u odd nz ι ψ B hy hr o hk nt n laur
  obtain ⟨cmp⟩ := multiplierPhaseCharacterIso (χ) B o z (Stacks.ArtinSchreier.etale_ring k z)
  let phase (a : S) := affineFourierPhase k (L) (originalOrderCharacter ι ψ n) B o a
  let iso : N ≅ phase ((ringIn) laur + w) := cmp ≪≫ (by rw [eq,orderTrace_originalCharacter]; exact Iso.refl _)
  let e := (compactCurveDirectImageEquiv U₀ (L) F 2).trans
    (((Stacks.DerivedIndexing.rightDerivedIso H 2).app (J.obj N) ≪≫
      (H.rightDerivedPlus (2:ℤ)).mapIso (J.mapIso iso)).toLinearEquiv.toAddEquiv)
  have zF : IsZero ((fourierCompactModuleFunctor U₀ (L) 2).obj F) :=
    ModuleCat.isZero_iff_subsingleton.mpr (@Function.Injective.subsingleton _ _ _ e.injective zero)
  exact zF.of_iso ((fourierCompactModuleFunctor U₀ (L) 2).mapIso (EndpointOrthogonality.characterPullback (χ) h base r z spec))

end DimensionGrowth.CubicRatio
