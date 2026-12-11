/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFibreSignedTower
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedGraphFibreLabels
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.GeometricWeightedPolynomialCompactModule

/-! The pullback of the selected universal coefficient to the localized
reduced closure of a marked graph is its original signed cut diagram. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
open Deligne BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m : ℕ} (S : Set (Vec (Alg k) m)) (a b : Fin m)
local notation "Ω" => Alg k
local notation "C₀" => fourierComponentRing S
local notation "q" => Ideal.Quotient.mk (vanishingIdeal (Alg k) S)
local notation "U" => Localization.Away ((q) (X b))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "loc" => algebraMap (C₀) (U)

/-- The geometric principal chart of the reduced affine closure, as a
closed subscheme of the marked affine open. -/
def markedGraphClosureMap : markedChartRing (Alg k) b →+* (U) :=
  principalChartMap (q) (X b) ((q) (X b)) rfl

instance markedGraphClosure_closed : IsClosedImmersion (sp (markedGraphClosureMap S b)) := by
  have h : IsClosedImmersion (sp (q)) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact MorphismProperty.of_isPullback (principalChartMap_isPullback (q) (X b) ((q) (X b)) rfl).flip h

variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] [Nontrivial (markedChartRing A b)] (e : A →ₐ[k] Alg k)
local notation "chart" => markedChartRing A b
local notation "coord" i:arg => algebraMap (Poly A m) (chart) (X i)
local notation "g" => (markedGraphClosureMap S b).comp (markedChartBaseChange b e.toRingHom)
local notation "Λ" => Integral k
variable (T : OpenClosedCut (Spec (.of (Poly A m))))
    (cut : T.pull (sp (MvPolynomial.map (σ := Fin m) e.toRingHom)) = canonicalSupportCut (Alg k) S (m+1))
    (cx : ∃ d, complexity S d) (non : S.Nonempty) (nz : ∀ x ∈ S, eval x (X b) ≠ 0)
    (odd : ringChar k ≠ 2) (et : Algebra.Etale (markedChartRing A b) (KummerSign.Cover (algebraMap (Poly A m) (markedChartRing A b) (X b))))
local notation "P" => polynomialConstructibleModel S (X a) cx non
local notation "Q" => polynomialConstructibleModel S (X b) cx non
local notation "raw" => signedTower (k := k) (coord a) (coord b) et
local notation "sel" => (T.pull (markedChartOpen A b)).selector (Λ)
local notation "pb" => arithmeticPullback (sp (g)) (ModuleCat.{0} (Λ))
local notation "ground" => ((algebraMap Ω (U)).comp (algebraMap k Ω)).toAlgebra

/-- All maps of the original integral signed diagram on the graph chart
agree with the restrictions of the selected ambient diagram. -/
def markedGraphClosureTowerIso :
    letI : Nontrivial (U) := (Q).unitChart_nontrivial nz
    letI := ground
    (raw) ⋙ (sel) ⋙ (pb) ≅ signedTower (k := k) ((loc) (q (X a))) ((loc) (q (X b)))
      ((Q).unitChartEtale odd nz) ⋙ (Q).unitChartCut := by
  letI : Nontrivial (U) := (Q).unitChart_nontrivial nz
  letI := ground
  let source := geometricPolynomialPhaseWithUnit (k := k) S (X a) (fun x ↦ eval x (X b))
  have square : sp (g) ≫ markedChartOpen A b = supportChartMap S (Spec.algebraMap (C₀) (U)) ≫
      sp (MvPolynomial.map (σ := Fin m) e.toRingHom) := by
    have comp : sp (g) = sp (markedGraphClosureMap S b) ≫ sp (markedChartBaseChange b e.toRingHom) :=
      Spec.map_comp (CommRingCat.ofHom (markedChartBaseChange b e.toRingHom)) (CommRingCat.ofHom (markedGraphClosureMap S b))
    have top : sp (markedChartBaseChange b e.toRingHom) ≫ markedChartOpen A b =
        markedChartOpen Ω b ≫ sp (MvPolynomial.map (σ := Fin m) e.toRingHom) :=
      (principalChartMap_isPullback (MvPolynomial.map (σ := Fin m) e.toRingHom)
        (X b) (X b) (map_X e.toRingHom b)).w
    rw [comp,Category.assoc,top,←Category.assoc]
    exact congrArg (· ≫ _) (principalChartMap_isPullback (q) (X b) ((q) (X b)) rfl).w
  have value (i : Fin m) : (g) (coord i) = (loc) (q (X i)) := by
    change markedGraphClosureMap S b (markedChartBaseChange b e.toRingHom (coord i)) = _
    rw [markedChartBaseChange,principalChartMap_apply,map_X,markedGraphClosureMap,principalChartMap_apply]
  have base (c : k) : (g) (algebraMap k (chart) c) = algebraMap Ω (U) (algebraMap k Ω c) := by
    change markedGraphClosureMap S b (markedChartBaseChange b e.toRingHom
      (algebraMap (Poly A m) (chart) (MvPolynomial.C (algebraMap k A c)))) = _
    rw [markedChartBaseChange,principalChartMap_apply,map_C,markedGraphClosureMap,principalChartMap_apply]
    exact congrArg (fun x : Ω ↦ (loc) (q (C x))) (e.commutes c)
  exact genericFibreSignedTowerIso source 0 (P) (Q) (coord a) (coord b) et (φ := e.toRingHom) T
    (markedChartOpen A b) (g) cut square base (value a) (value b) odd nz cx.choose_spec

end DimensionGrowth.Fourier
