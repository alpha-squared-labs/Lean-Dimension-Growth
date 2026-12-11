/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreLeray
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreChart
import all DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceComparison

/-! Splitting the first coordinate of the regular ternary chart identifies
its signed compact degree six with that of the punctured-line fibration. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.RegularTernaryCentre
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
  EllipticArtinSchreier KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (a d : Alg k)
local notation "K" => Alg k
local notation "P" => Poly (Alg k) 2
local notation "B₀" => Poly (Alg k) 3
local notation "A₀" => Localization.Away (maskPolynomial a d)
local notation "x₀" => algebraMap (B₀) (A₀) (MvPolynomial.X 0)
local notation "Λ" => Integral k

/-- Any regular additive phase on the original principal open has
vanishing signed degree six for an odd power of its first coordinate. -/
theorem gaussChart_oddTopRank (odd : ringChar k ≠ 2) (m : ℕ) (hm : Odd m) (r : A₀)
    (et : Algebra.Etale (A₀) (Cover ((x₀)^m))) (V : TauCeti.Compactification (Spec.algebraMap K (A₀)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI := Localization.Away.isDomain (maskPolynomial_ne_zero a d)
    compactTowerRank V.j (signedTower (k:=k) r ((x₀)^m) et) ι ψ 6 = 0 := by
  let := Localization.Away.isDomain (maskPolynomial_ne_zero a d)
  let a' : P := MvPolynomial.C a
  let d' : P := MvPolynomial.C d
  let D := lineMask a' d'
  let A' := Localization.Away D
  have nz : D ≠ 0 := (lineMask_monic a' d').ne_zero
  let := Localization.Away.isDomain nz
  let t := algebraMap (Polynomial (P)) A' Polynomial.X
  let split := MvPolynomial.finSuccEquiv K 2
  have first : split (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have const (c : K) : split (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simp [split,MvPolynomial.finSuccEquiv_apply]
  have mask : split (maskPolynomial a d) = D := by
    simp only [maskPolynomial,map_mul,map_sub,first,const]
    rfl
  let e := localizedEquiv split.toRingEquiv (maskPolynomial a d) D mask
  have coord : e (x₀) = t := (localizedEquiv_base split.toRingEquiv _ D mask _).trans
    (congrArg (algebraMap (Polynomial (P)) A') first)
  let := (e.toRingHom.comp (algebraMap k (A₀))).toAlgebra
  let s := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso s := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))
  let g := Spec.algebraMap K (P)
  have structure_eq : s ≫ Spec.algebraMap K (A₀) = parameterStructure D ≫ g := by
    change Spec.map _ ≫ Spec.map _ = (Spec.map _ ≫ Spec.map _) ≫ Spec.map _
    simp only [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change e (algebraMap K (A₀) c) = algebraMap (Polynomial (P)) A' (Polynomial.C (MvPolynomial.C c))
    rw [IsScalarTower.algebraMap_apply K (B₀) (A₀)]
    exact (localizedEquiv_base split.toRingEquiv _ D mask _).trans
      (congrArg (algebraMap (Polynomial (P)) A') (const c))
  let V' := V.precomp s structure_eq
  have dim : topologicalKrullDim (Spec (.of (P)) : Scheme.{0}) ≤ (2:ℕ) := by
    change topologicalKrullDim (PrimeSpectrum (P)) ≤ (2:ℕ)
    simp [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero odd)⟩
  have two : IsUnit (2:A') := by simpa only [map_ofNat] using
    (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A')
  let et' := (cover_finiteEtale (t^m) ((lineMask_unit a' d').pow m) two).1
  have : IsNoetherian (Spec (.of A')) := by
    have : IsNoetherianRing A' := IsLocalization.isNoetherianRing (Submonoid.powers D) _ inferInstance
    infer_instance
  let T := signedTower (k:=k) r ((x₀)^m) et
  let tower := signedTower_baseChange (k:=k) e.toRingHom (fun _ ↦ rfl) r ((x₀)^m) (e r) (t^m) rfl
    ((map_pow e _ _).trans (congrArg (·^m) coord)) et et'
  let coords := Fourier.interiorCompact V s structure_eq (Λ) 6
  let spec := (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso (Functor.isoWhiskerLeft T coords))
  exact spec.toLinearEquiv.finrank_eq.trans ((compactTowerRank_congr V'.j tower ι ψ 6).trans
    (lineProjection_topRank a' d' odd m hm (e r) et' nz g (polynomialSpaceCompactification K 2) dim V' ι ψ))

end DimensionGrowth.RegularTernaryCentre
