/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericCompactLisse
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedFirstPrecision
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderPhaseStalk
import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualCoefficient
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientTensorChange
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFiniteEtaleLisse

/-! All positive precisions of the original signed Fourier coefficient,
viewed in the character order before the actual compact direct image. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier EtaleLinearHom KummerSign
  ArtinSchreierTwist.FiniteCoefficients Stacks.ConstantSheaf
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "h₀" => (characterOrderMap ι ψ).toRingHom
local notation "X" => Spec (CommRingCat.of A)
local notation "L" => (extendCoeff (X) (h₀)).obj (signSheaf u et (Integral k))
local notation "D" => orderTraceDiagram ι ψ k r
local notation "upO" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "q" n:arg => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^((n:ℕ)+1))
local notation "qₙ" n:arg => (orderLevelMap ι ψ ((n:ℕ)+1)).comp (modPow k (n+1))
local notation "G" n:arg => finiteEtaleSignedCoefficient (qₙ n) u et r (originalOrderCharacter ι ψ n)

/-- A single fixed coefficient category for every signed dyadic level.
The Kummer line is extended from the universal integral sign coefficient. -/
abbrev signedPrecisionDiagram : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) (X) :=
  (D) ⋙ tensorCoefficientRight (L) ⋙ (upO)

local notation "T" => signedPrecisionDiagram ι ψ u et r

/-- Restriction of the original finite signed sheaf along the order quotient,
including its Kummer tensor, gives exactly the fixed-category level. -/
def signedPrecisionDiagram_levelIso (n : ℕ) : (T).obj (op (n+1)) ≅
    (etaleModuleRestrictScalars (q n) (X)).obj (G n) := by
  let U := sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (characterOrderLevel ι ψ (n+1)))
  let add := ArtinSchreierTwist.characterSheaf r (ArtinSchreierTwist.finiteEtale_fibre k A r).1
    (orderTraceCharacterLevel ι ψ k (n+1))
  let reduce := restrictCoeff (X) (q n)
  have sign : (extendCoeff (X) (q n)).obj (L) ≅ (extendCoeff (X) (qₙ n)).obj (signSheaf u et (Integral k)) := by
    rw [orderLevelMap_comp]
    exact extendCoeffComposite (h₀) (q n) _
  let iso := (upO).mapIso (residualCoefficientTensorIso (q n) (X) add (L) ≪≫
    reduce.mapIso (Iso.refl add ⊗ᵢ sign))
  refine iso ≪≫ ?_
  dsimp only [add]
  rw [orderTrace_originalCharacter]
  exact Iso.refl _

/-- Every genuine transition on the signed diagram has the entire first
positive precision as its kernel in the character-order module category. -/
theorem signedPrecisionDiagram_successor (unit : IsUnit u) (odd : ringChar k≠2) (n : ℕ) :
    ∃ (i : (T).obj (op 1) ⟶ (T).obj (op (n+1)))
      (w : i ≫ (T).map (homOfLE n.le_succ).op=0), (ShortComplex.mk i _ w).ShortExact := by
  have two : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A)
  have line := extendLine (h₀) _ (signSheaf_isLocallyLine (R:=Integral k) u et unit two)
  have free := liftedLine_locallyFree (O) (L) line
  obtain ⟨i,w,seq⟩ := orderPhaseDiagram_successor_shortExact ι ψ k odd r n
  let S := ShortComplex.mk i _ w
  let U := (upO)
  have : U.Additive := ⟨by intros; rfl⟩
  have : PreservesFiniteLimits U := liftModuleFiniteLimits (O) (X)
  have : PreservesFiniteColimits U := liftModuleFiniteColimits (O) (X)
  let M := (S.map (tensorCoefficientRight (L))).map U
  exact ⟨M.f,M.zero,(compactCoefficient_tensorShortExact (L) free S seq).map_of_exact U⟩

end DimensionGrowth.Fourier
