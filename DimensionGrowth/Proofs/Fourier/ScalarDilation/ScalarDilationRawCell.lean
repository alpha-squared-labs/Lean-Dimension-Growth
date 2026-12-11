/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalGraphAmbientChart
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationCellTower
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseLineSquare

/-! The pushout of a signed cell over any changed parameter algebra.
The same affine cell computes the projection to the phase line and the
one to the parameter base after forgetting the phase coordinate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
    {S : Type} [CommRing S] (α : Poly (IntegralPatternRing (p+n+2) b s) p →+* S)
local notation "rows" => IntegralPatternRing (p+n+2) b s
local notation "idx" => integralSignedGraphPhaseIndices p n
local notation "keep" => integralSignedGraphParameterIndex p n
local notation "wgt" => integralSignedGraphWeightIndex p n
local notation "src" => integralSignedCellRing s (p+n+2) a (wgt)
local notation "φ" => (CommRingCat.ofHom (originalPhaseLineMap α) : CommRingCat.of (Poly (rows) (p+1)) ⟶ CommRingCat.of (Polynomial S))
local notation "inc" => principalEquationPolynomial (integralSignedCellIdeal s (p+n+2) a)
  (integralSignedCellDenominator s (p+n+2) a (wgt))
local notation "γ" => (CommRingCat.ofHom ((inc).comp (rename (R:=rows) (idx)).toRingHom) :
  CommRingCat.of (Poly (rows) (p+1)) ⟶ CommRingCat.of (src))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "pr" => Spec.algebraMap S (Polynomial S)
abbrev scaledRawCellRing := pushout (φ) (γ)
abbrev scaledRawCellLine : Polynomial S →+* scaledRawCellRing s a α := (pushout.inl (φ) (γ)).hom
abbrev scaledRawCellInclusion : (src) →+* scaledRawCellRing s a α := (pushout.inr (φ) (γ)).hom
local notation "g" => scaledRawCellLine s a α
local notation "t" => scaledRawCellInclusion s a α
local notation "base" => (g).comp (Polynomial.C : S →+* Polynomial S)

theorem scaledRawCell_phaseSquare : IsPullback (sp (t)) (sp (g)) (integralSignedCellProjection s a (wgt) (idx))
    (sp (originalPhaseLineMap α)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (IsPushout.of_hasPushout (φ) (γ))).flip

theorem scaledRawCell_baseSquare : IsPullback (sp (t)) (sp (base)) (integralSignedCellProjection s a (wgt) (keep))
    (sp α) := by
  have eq : sp (base) = sp (g) ≫ (pr) := by rw [Spec.algebraMap,← Spec.map_comp]; rfl
  rw [eq,← forgetPhase_projection s a]
  exact (scaledRawCell_phaseSquare s a α).paste_vert (originalPhaseLine_square α)

theorem scaledRawCell_phase : (g) Polynomial.X =
    (t) (integralSignedCellCoordinate s (p+n+2) a (wgt) ((0 : Fin 2).natAdd (p+n))) := by
  let z := (X (Fin.last p) : Poly (rows) (p+1))
  have eq := congrArg (fun f : CommRingCat.of (Poly (rows) (p+1)) ⟶ scaledRawCellRing s a α ↦ f.hom z)
    (IsPushout.of_hasPushout (φ) (γ)).w
  change (g) ((originalPhaseLineMap α) z) = (t) ((inc) (rename (idx) z)) at eq
  change (g) Polynomial.X = (t) ((inc) (X ((0 : Fin 2).natAdd (p+n))))
  simpa only [z,originalPhaseLineMap,eval₂Hom_X',Fin.lastCases_last,rename_X,integralSignedGraphPhaseIndices]
    using eq

/-- The two ways to specialize the coefficients and phase-line coordinates
agree as ring maps, including after arbitrary further extension. -/
theorem scaledParameterLineMap_eq {K : Type} [Field K] (θ : (rows) →+* K) (Q : PrimeSpectrum (Poly K p))
    (β : (Poly K p ⧸ Q.asIdeal) →+* S) :
    originalPhaseLineMap (β.comp ((Ideal.Quotient.mk Q.asIdeal).comp (MvPolynomial.map θ))) =
      phaseRootModelMap (MvPolynomial.map (σ:=Fin (p+1)) θ) Q (Polynomial.mapRingHom β) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [originalPhaseLineMap,phaseRootModelMap,lastPhasePolynomial,finSuccEquiv_apply]
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [originalPhaseLineMap,phaseRootModelMap,lastPhasePolynomial,finSuccEquiv_X_zero]
    · have rot : finRotate (p+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      simp [originalPhaseLineMap,phaseRootModelMap,lastPhasePolynomial,rot,finSuccEquiv_X_succ]
end DimensionGrowth.Fourier
