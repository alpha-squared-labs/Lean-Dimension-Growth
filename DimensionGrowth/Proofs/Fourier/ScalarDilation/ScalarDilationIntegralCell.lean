/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationSpecializedCell

/-! Compact integration of a bounded original cell for every invertible
phase scale on a smooth integral base over its parameter cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k K : Type} [Field k] [Fintype k] [Field K] {b p n : ℕ} (s : IntegralPatternFormat b)
    (a : Finset (Fin s.1.val)) (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p))
    {S : Type} [CommRing S] [IsDomain S] (β : (Poly K p ⧸ Q.asIdeal) →+* S) [Algebra k S] (c : Sˣ)
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "idx" => integralSignedGraphPhaseIndices p n
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (weight) (weight)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (weight)).1
local notation "π" => integralSignedCellProjection s a (weight) (idx)
local notation "param" => Spec.map (CommRingCat.ofHom (phaseRootModelMap (MvPolynomial.map θ) Q (Polynomial.mapRingHom β)))
local notation "proj" => Spec.algebraMap S (Polynomial S)
local notation "phase" => (Polynomial.C (c:S)*Polynomial.X)
local notation "I" R:arg g:arg => etaleModuleInverseImage.{0,0} R g

/-- All finite binary coefficient algebras on the actual two-stage
compact integral of the specified original cell, with phase c times the
last phase coordinate and with the original sign. -/
def scaledOriginalCellLisse : Prop :=
  ∀ (W : Scheme.{0}) (t : W ⟶ Spec (.of (integralSignedCellRing s (p+n+2) a (weight))))
    (g : W ⟶ Spec (.of (Polynomial S))), IsPullback t g (π) (param) →
    ∀ (j : CompactificationOf (Over.mk g)) (C : CompactificationOf (Over.mk (proj)))
      (Λ : Type) [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ] (_ : ZMod 2 →+* Λ) (χ : AddChar k Λ)
      (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
      (i : ℤ), let L := affineFourierPhase k Λ χ B o (phase)
      let M := (I Λ t).obj (finiteKummerCoefficient (u) (et) Λ) ⊗ (I Λ g).obj L
      IsFiniteTypeLocallyConstant Λ (Spec (.of S)).smallEtaleTopology
        ((DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedLowerShriek.{0,0} (proj) C Λ).obj
          ((derivedLowerShriek.{0,0} g j Λ).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj M))))

/-- The reduced marking and closed-root cut are imposed before extension
of the parameter ring. They then work for every invertible scale. -/
theorem scaledOriginalCellLisse_of_marking [Algebra K S] [Algebra.Smooth K S]
    (d : Poly K (p+1)) (h : Poly K p) (unit : IsUnit (β (Ideal.Quotient.mk Q.asIdeal h)))
    (same : hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (Ideal.Quotient.mk Q.asIdeal h))
    (closed : integralCellClosedRootLisse p n s a θ Q d h)
    (cut : integralProjectedCellKummerLisseOn p n s a (idx) (ZMod 2) θ (phaseCylinderPrime Q) d)
    (N : ℕ) (bound : integralProjectedCell_binaryStalkBound p n s a (idx) N) (large : N < ringChar k)
    (odd : ringChar k ≠ 2) : scaledOriginalCellLisse (k:=k) s a θ Q β c := by
  intro W t g square j C Λ _ _ _ ρ χ B o i
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  have := integralSignedCellProjection_finitePresentation s a (weight) (idx)
  have : LocallyOfFiniteType g := MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType) square inferInstance
  have : IsSeparated g := MorphismProperty.of_isPullback (P:=@IsSeparated) square inferInstance
  have : QuasiCompact g := MorphismProperty.of_isPullback (P:=@QuasiCompact) square inferInstance
  let H := Ideal.Quotient.mk Q.asIdeal h
  let G := componentPhaseBoundaryPolynomial Q d
  obtain ⟨q,mon,sep,div,m,pow⟩ := same
  let γ : Localization.Away H →+* S := IsLocalization.Away.lift H unit
  have agree : γ.comp (algebraMap _ (Localization.Away H)) = β := IsLocalization.Away.lift_comp ..
  have eq : (G.map (algebraMap _ (Localization.Away H))).map γ = G.map β := by rw [Polynomial.map_map,agree]
  have div' : q.map γ ∣ G.map β := eq ▸ Polynomial.map_dvd γ div
  have pow' : G.map β ∣ (q.map γ)^m := by
    rw [← eq,← Polynomial.map_pow]
    exact Polynomial.map_dvd γ pow
  have good := scaledCell_openBinaryRows s a θ Q d β t g j square cut N bound
  exact scaledSignedIntegral_lisse k K c (G.map β) (q.map γ) (u) (et) t g j C ρ χ B o
    (mon.map γ) sep.map div' pow' odd (fun w ↦ (good w).1) (fun w x ↦ ((good w).2 x).trans_lt large)
    (scaledCell_closedBinaryRows s a θ Q d β t g j square h closed unit _ (mon.map γ) sep.map div') i
end DimensionGrowth.Fourier
