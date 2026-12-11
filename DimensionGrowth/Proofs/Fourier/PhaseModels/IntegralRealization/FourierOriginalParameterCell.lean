/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCellDirectImage
public import Mathlib.Algebra.Category.Ring.Constructions

/-! The specialized cell over the marked parameter as an affine pushout.
Its phase and sign retain their original polynomial coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
  Stacks.ConstantSheaf Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
local notation "wIdx" => integralSignedGraphWeightIndex p n
local notation "keep" => integralSignedGraphPhaseIndices p n
local notation "rows" => IntegralPatternRing (p+n+2) b s
local notation "src" => integralSignedCellRing s (p+n+2) a (wIdx)
local notation "c₀" => Ideal.Quotient.mk Q.asIdeal h
local notation "baseRing" => Localization.Away (c₀)
local notation "lineRing" => Polynomial (baseRing)
local notation "β" => (CommRingCat.ofHom (phaseRootModelMap (MvPolynomial.map (σ:=Fin (p+1)) θ) Q
  (Polynomial.mapRingHom (algebraMap (Poly K p ⧸ Q.asIdeal) (baseRing)))) :
  CommRingCat.of (Poly (rows) (p+1)) ⟶ CommRingCat.of (lineRing))
local notation "cell" => principalEquationPolynomial (integralSignedCellIdeal s (p+n+2) a)
  (integralSignedCellDenominator s (p+n+2) a (wIdx))
local notation "γ" => (CommRingCat.ofHom ((cell).comp (rename (R:=rows) (keep)).toRingHom) :
  CommRingCat.of (Poly (rows) (p+1)) ⟶ CommRingCat.of (src))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : baseRing →+* lineRing))

abbrev originalParameterCellRing : CommRingCat := pushout (β) (γ)
local notation "T" => originalParameterCellRing s a θ Q h
abbrev originalParameterCellMap : (lineRing) →+* (T) := (pushout.inl (β) (γ)).hom
abbrev originalParameterCellInclusion : (src) →+* (T) := (pushout.inr (β) (γ)).hom
local notation "g" => originalParameterCellMap s a θ Q h
local notation "t" => originalParameterCellInclusion s a θ Q h
local notation "coord" i:arg => integralSignedCellCoordinate s (p+n+2) a (wIdx) i
local notation "asIdx" => ((0 : Fin 2).natAdd (p+n))

theorem originalParameterCell_square : IsPullback (sp (t)) (sp (g))
    (integralSignedCellProjection s a (wIdx) (keep)) (Spec.map (β)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (IsPushout.of_hasPushout (β) (γ))).flip

/-- The element used by the Artin–Schreier coefficient really is the
chosen value coordinate of the original graph cell. -/
theorem originalParameterCell_phase : (g) Polynomial.X = (t) (coord (asIdx)) := by
  let z := (X (Fin.last p) : Poly (rows) (p+1))
  have eq := congrArg (fun f : CommRingCat.of (Poly (rows) (p+1)) ⟶ T ↦ f.hom z)
    (IsPushout.of_hasPushout (β) (γ)).w
  change (g) ((β).hom z) = (t) ((γ).hom z) at eq
  have left : (β).hom z = Polynomial.X := by
    change ((((lastPhasePolynomial (map θ z)).map (Ideal.Quotient.mk Q.asIdeal)).map (algebraMap _ (baseRing)))) = _
    simp [z,lastPhasePolynomial,finSuccEquiv_X_zero]
  have right : (γ).hom z = coord (asIdx) := by
    change (cell) (rename (keep) z) = (cell) (X (asIdx))
    simp [z,integralSignedGraphPhaseIndices]
  simpa only [left,right] using eq

variable (k : Type) [Field k] [Fintype k] [Algebra k (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))]
local instance cellAlgebra : Algebra k (T) := ((g).comp (algebraMap k (lineRing))).toAlgebra
local notation "weight" => (t) (coord (wIdx))
local notation "value" => (t) (coord (asIdx))
local notation "et'" => (KummerSign.cover_finiteEtale (weight) ((integralSignedCell_units s (p+n+2) a (wIdx)).2.map (t))
  (by simpa only [map_ofNat] using (integralSignedCell_units s (p+n+2) a (wIdx)).1.map (t))).1

/-- On any nonzero specialized cell algebra, the one-step compact image
with the signed coefficient of the two actual graph coordinates is lisse. -/
theorem originalParameterCell_native [Nontrivial (T)] (localOn : integralOriginalCellPhaseLisse s a θ Q h k)
    {D Λ : Type} [CommRing D] [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
    (ρ : ZMod 2 →+* Λ) (red : D →+* Λ) (χ : AddChar k Λ)
    (J : CompactificationOf (Over.mk ((sp (g)) ≫ π))) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ (Spec (.of (baseRing))).smallEtaleTopology
      (PhasePair.relativeCompactCohomology Λ ((sp (g)) ≫ π) J
        (finiteEtaleSignedCoefficient red (weight) (et') (value) χ) i) := by
  let f : lineRing →ₐ[k] (T) := { (g) with commutes' := fun _ ↦ rfl }
  let B := BigEtaleSite.containing (Spec (.of (T)))
  let o := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  rw [← originalParameterCell_phase s a θ Q h]
  exact integralOriginalCellPhaseLisse.affineSigned s a θ Q h k localOn ρ χ B o red (t) f
    (originalParameterCell_square s a θ Q h) (et') J i

end DimensionGrowth.Fourier
