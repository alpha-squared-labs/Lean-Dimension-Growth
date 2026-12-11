/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotStrata
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerCoverLevel

/-! Restriction of the original regular Artin–Schreier coefficient in the
actual affine coordinates of each unit and incidence stratum. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2))
local notation "slopes" => E.freeCoefficientPolynomial h l
local notation "phase" A:arg => MvPolynomial.map (chartMap A) (E.freeVariablePolynomial h l)
local notation "Λ" => Integral k
local notation "T" A:arg => fourierIntegralLevelDiagram (k := k) (phase A)
local notation "Z" => incidenceChart D (slopes)
local notation "cZ" => affineIncidenceInclusion D (slopes)

/-- The polynomial on the incidence chart is obtained by the actual map
on coordinate rings at every finite precision. -/
@[no_expose] def affineIncidenceLevel [Nontrivial (chartRing D)] [Nontrivial (chartRing (Z))] (a : ℕ) :
    (arithmeticPullback (cZ) (ModuleCat.{0} (Λ))).obj ((T D).obj (op a)) ≅ (T (Z)).obj (op a) := by
  let b : chartRing D →+* chartRing (Z) := chartClosedMap D (List.ofFn (slopes))
  let g := MvPolynomial.map (σ := Fin f) b
  have eq : b.comp (chartMap D) = chartMap (Z) := RingHom.ext fun p ↦ chartClosedMap_apply D _ p
  refine fourierIntegralLevel_pullback_nontrivial (k := k) g ?_ (phase D) (phase (Z)) ?_ a
  · intro x
    change g (MvPolynomial.C (chartMap D (MvPolynomial.C (algebraMap k (Alg k) x)))) = _
    rw [show g _ = _ from MvPolynomial.map_C b _]
    exact congrArg MvPolynomial.C (DFunLike.congr_fun eq _)
  · exact (MvPolynomial.map_map (chartMap D) b _).trans (congrArg (fun hom ↦ MvPolynomial.map hom (E.freeVariablePolynomial h l)) eq)

variable (i : Fin f)
local notation "U" => unitChart D (slopes) i
local notation "L" => earlierSlopes (slopes) i
local notation "P" => chartAppendEquations D (L)
local notation "c" => affineClosedPivot D f (L)
local notation "u" => affineOpenPivot (P) f ((slopes) i)

/-- On each unit chart the restricted coefficient is the universal additive
character of the original polynomial with its prescribed chart coefficients. -/
@[no_expose] def affineUnitStratumLevel [Nontrivial (chartRing D)] [Nontrivial (chartRing (U))] (a : ℕ) :
    (arithmeticPullback ((u) ≫ (c)) (ModuleCat.{0} (Λ))).obj ((T D).obj (op a)) ≅ (T (U)).obj (op a) := by
  let b := chartClosedMap D (L)
  let o : chartRing (P) →+* chartRing (U) := chartOpenMap (P) ((slopes) i)
  let g := (MvPolynomial.map (σ := Fin f) o).comp (MvPolynomial.map b)
  have sq : (u) ≫ (c) = Spec.map (CommRingCat.ofHom g) := by rw [←Spec.map_comp]; rfl
  rw [sq]
  have eq : o.comp (b.comp (chartMap D)) = chartMap (U) := RingHom.ext fun p ↦ by
    change o (chartClosedMap D (L) (chartMap D p)) = _
    rw [chartClosedMap_apply]
    exact chartOpenMap_apply (P) _ p
  refine fourierIntegralLevel_pullback_nontrivial (k := k) g ?_ (phase D) (phase (U)) ?_ a
  · intro x
    change (MvPolynomial.map o) ((MvPolynomial.map b) (MvPolynomial.C (chartMap D (MvPolynomial.C (algebraMap k (Alg k) x))))) = _
    rw [MvPolynomial.map_C,MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (DFunLike.congr_fun eq _)
  · change (MvPolynomial.map o) ((MvPolynomial.map b) (phase D)) = _
    rw [MvPolynomial.map_map,MvPolynomial.map_map]
    exact congrArg (fun hom ↦ MvPolynomial.map hom (E.freeVariablePolynomial h l)) eq

end DimensionGrowth.Endpoint
