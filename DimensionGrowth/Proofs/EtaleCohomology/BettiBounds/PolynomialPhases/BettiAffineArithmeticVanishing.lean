/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderArithmeticChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingSmoothAdditive
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiRestrictedAffineEuler
import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseFibre
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! Low compact cohomology of the arithmetic additive character on every affine section. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
open Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {M : Type} [Field M] [Fintype M] [Algebra k M]
    (B : BigEtaleSite.{0})
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
    {d : ℕ} (x : GeometricPoint (Spec (.of (Poly M d))))
    (j : CompactificationOf (Over.mk (Spec.algebraMap M (Poly M d))))

section GeometricModel
variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra M Ω] [IsAlgClosure M Ω]
local notation "A" => Poly M d
local notation "S" => Poly (Ω) d
local notation "f" => Spec.algebraMap M (A)
local notation "g" => Spec.algebraMap (Ω) (S)

local notation "φ" => MvPolynomial.mapAlgHom (σ:=Fin d) (Algebra.ofId M (Ω))
local notation "O" => ↥(characterOrder ι ψ)
local notation "up" => sheafCompose (Spec (.of (S))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))

theorem affinePhase_geometricRanksOver (odd : ringChar k ≠ 2) (P : A) :
    ∃ J : CompactificationOf (Over.mk (g)), ∀ q : ℕ,
      multiplierCompactOrderRank ι ψ (g) J q (orderTraceDiagram ι ψ M ((φ) P) ⋙ (up)) =
      affineCharacterCompactRank ι ψ B x j P q := by
  let p := Spec.map (CommRingCat.ofHom (φ).toRingHom)
  have sq : IsPullback p (g) (f) (specAlgebraMap M (Ω)) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (algebraMap M (Ω)) (Fin d))).flip
  have : LocallyOfFiniteType (f) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (g) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsNormal (Spec (.of (A))) := isNormal_spec_of_isIntegrallyClosed (A)
  exact orderPhase_geometricRank_onChart (L:=M) ι ψ P x B
    (schemeSizeBelow_spec_mvPolynomial M B (Fin d)) j (φ) (g) sq odd

end GeometricModel

local notation "Ω" => AlgebraicClosure M
local notation "A" => Poly M d
local notation "S" => Poly (Ω) d
local notation "f" => Spec.algebraMap M (A)
local notation "g" => Spec.algebraMap (Ω) (S)

local notation "φ" => MvPolynomial.mapAlgHom (σ:=Fin d) (Algebra.ofId M (Ω))
local notation "O" => ↥(characterOrder ι ψ)
local notation "up" => sheafCompose (Spec (.of (S))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))

theorem affinePhase_geometricRanks (odd : ringChar k ≠ 2) (P : A) :
    ∃ J : CompactificationOf (Over.mk (g)), ∀ q : ℕ,
      multiplierCompactOrderRank ι ψ (g) J q (orderTraceDiagram ι ψ M ((φ) P) ⋙ (up)) =
      affineCharacterCompactRank ι ψ B x j P q :=
  affinePhase_geometricRanksOver ι ψ B x j (AlgebraicClosure M) odd P

/-- All degrees strictly below the affine dimension vanish for the arithmetic
character, including when the phase polynomial is constant. -/
theorem affineCharacterCompactRank_below (odd : ringChar k ≠ 2) (P : A) (q : ℕ) (low : q < d) :
    affineCharacterCompactRank ι ψ B x j P q = 0 := by
  have nz : (2:M) ≠ 0 := Ring.two_ne_zero ((Algebra.ringChar_eq k M) ▸ odd)
  have : NeZero (2:(Ω)) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap M (Ω))).mpr nz⟩
  have : SmoothOfRelativeDimension d (g) := smoothOfRelativeDimension_specMap_C (Ω) d
  obtain ⟨J,hJ⟩ := affinePhase_geometricRanks ι ψ B x j odd P
  let C := TauCeti.Compactification.ofHom J.immersion J.toBase («f» := (g)) J.obj.hom.w
  exact (hJ q).symm.trans ((orderSystemRank_eq_multiplierRank ι ψ C q (orderTraceDiagram ι ψ M (φ P))).symm.trans
    (smoothAffine_orderRank_below ι ψ M (Ω) (φ P) d C odd q low))

end DimensionGrowth.BettiPhaseGraph
