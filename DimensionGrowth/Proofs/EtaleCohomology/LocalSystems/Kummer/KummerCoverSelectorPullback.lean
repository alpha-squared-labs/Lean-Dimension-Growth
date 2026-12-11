/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCanonicalSelectorStability
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerCoverLevel
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPhaseCoordinatePullback
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.FinitePresentation

/-! Pullback of the constructible mask along the original quadratic cover
in the eight-variable endpoint estimates. The projection of the reduced closures is finite free
of rank two, including along the boundary of the unit chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Polynomial
namespace DimensionGrowth.Twists
open FourierConstructibleCurve KummerSign EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
open scoped TensorProduct
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {p n m b c : ℕ} (T : Twists k p n m)
    (z : Vec (Alg k) p)
local notation "S₀" => T.domain z
local notation "Y₀" => T.kummerCover.domain z
local notation "A" => fourierComponentRing S₀
local notation "B" => fourierComponentRing Y₀
local notation "u" => Ideal.Quotient.mk (vanishingIdeal (Alg k) (S₀)) (T.kummerUnitPolynomial z)
local notation "π" => Spec.map (CommRingCat.ofHom (T.kummerClosurePull z).toRingHom)

private theorem quadraticProjection_open {R : Type} [CommRing R] [Nontrivial R] [IsNoetherianRing R] (v : R) :
    IsOpenMap (PrimeSpectrum.comap (AdjoinRoot.of (equation v))) := by
  have mon : (equation v).Monic := monic_X_pow_sub_C _ (by decide)
  have degree : (equation v).natDegree = 2 := natDegree_X_pow_sub_C ..
  let basis : Module.Basis (Fin 2) R (Cover v) :=
    (AdjoinRoot.powerBasisAux' mon).reindex (finCongr degree)
  let : Module.Free R (Cover v) := Module.Free.of_basis basis
  let : Module.Finite R (Cover v) := Module.Finite.of_basis basis
  let : Algebra.FinitePresentation R (Cover v) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := R) (S := Cover v)

omit [Fintype k] in
theorem kummerClosure_isOpenMap (size : T.size b) (odd : ringChar k ≠ 2) (pt : (S₀).Nonempty) :
    IsOpenMap (π) := by
  let := (T.kummerClosure_nontrivial z pt).1
  let e := (T.kummerClosureEquiv z size odd).toRingEquiv
  have fac : (T.kummerClosurePull z).toRingHom = e.toRingHom.comp (AdjoinRoot.of (equation (u))) :=
    RingHom.ext (fun a ↦ (T.kummerClosureMap_base z a).symm)
  change IsOpenMap (PrimeSpectrum.comap (T.kummerClosurePull z).toRingHom)
  rw [fac, PrimeSpectrum.comap_comp]
  exact (quadraticProjection_open (u)).comp
    (PrimeSpectrum.isHomeomorph_comap_of_bijective e.bijective).isOpenMap

/-- On the two independently presented closures, selecting the actual
constructible locus commutes with pullback of every coefficient sheaf. -/
@[no_expose] def kummerClosure_selectorPullback (R : Type) [CommRing R] (size : T.size b)
    (cover : T.kummerCover.size c) (odd : ringChar k ≠ 2) (pt : (S₀).Nonempty) :
    Deligne.chartSelector (S₀) (𝟙 _) R ⋙ arithmeticPullback (π) (ModuleCat.{0} R) ≅
      arithmeticPullback (π) (ModuleCat.{0} R) ⋙ Deligne.chartSelector (Y₀) (𝟙 _) R := by
  apply EndpointOrthogonality.chartSelector_openMapIso R (S₀) (Y₀) (T.baseFibre_complexity size z)
    (T.kummerCover.baseFibre_complexity cover z) (𝟙 _) (𝟙 _) (π) (T.kummerClosure_isOpenMap z size odd pt)
  change (π) ⁻¹' fourierSchemeDomain (S₀) (T.baseFibre_complexity size z) =
    fourierSchemeDomain (Y₀) (T.kummerCover.baseFibre_complexity cover z)
  exact (T.kummerClosure_mask z (T.baseFibre_complexity size z)
    (T.kummerCover.baseFibre_complexity cover z)).symm

/-- The masked Artin–Schreier diagram pulls back to the square-root cover of the quadratic unit,
compatibly with every precision reduction. -/
@[no_expose] def kummerClosure_maskedIntegralTower (w : Vec (Alg k) m) (size : T.size b)
    (cover : T.kummerCover.size c) (odd : ringChar k ≠ 2) (pt : (S₀).Nonempty) :
    letI := (T.kummerClosure_nontrivial z pt).1
    letI := (T.kummerClosure_nontrivial z pt).2
    letI := ((algebraMap (Alg k) (A)).comp (algebraMap k (Alg k))).toAlgebra
    letI := ((algebraMap (Alg k) (B)).comp (algebraMap k (Alg k))).toAlgebra
    let r := Ideal.Quotient.mk (vanishingIdeal (Alg k) (S₀)) (T.phasePolynomial z w)
    let s := Ideal.Quotient.mk (vanishingIdeal (Alg k) (Y₀)) (T.kummerCover.phasePolynomial z w)
    (fourierIntegralLevelDiagram (k := k) r ⋙ Deligne.chartSelector (S₀) (𝟙 _) (Integral k)) ⋙
      arithmeticPullback (π) (ModuleCat.{0} (Integral k)) ≅
      fourierIntegralLevelDiagram (k := k) s ⋙ Deligne.chartSelector (Y₀) (𝟙 _) (Integral k) := by
  letI := (T.kummerClosure_nontrivial z pt).1
  letI := (T.kummerClosure_nontrivial z pt).2
  letI := ((algebraMap (Alg k) (A)).comp (algebraMap k (Alg k))).toAlgebra
  letI := ((algebraMap (Alg k) (B)).comp (algebraMap k (Alg k))).toAlgebra
  let phase := EndpointOrthogonality.phaseCoordinatePullback (k := k) (T.kummerClosurePull z).toRingHom
    (fun x ↦ (T.kummerClosurePull z).commutes (algebraMap k (Alg k) x)) _ _ (T.kummerClosure_phase z w)
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (T.kummerClosure_selectorPullback z (Integral k) size cover odd pt) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight phase _

end DimensionGrowth.Twists
