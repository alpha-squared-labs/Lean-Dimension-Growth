/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks

/-! The signed compact group on a principal locus and on an isomorphic affine chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.RegularTernaryCentre
open BettiPhaseGraph ConstructiblePhaseModel FourierConstructibleCurve EndpointOrthogonality EllipticArtinSchreier
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option synthInstance.maxHeartbeats 230000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
local notation "Λ" => Integral k
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- A chosen identification of a principal graph algebra with an affine chart
transports the full signed compact rank onto that same chart. -/
theorem signedOnAffineChart {n : ℕ} {S : Set (Vec K n)} {v u : Vec K n → K}
    (M : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
    (g : Poly K n) (principal : ∀ z : zeroLocus K (vanishingIdeal K S), z.val ∈ S ↔ eval z.val g ≠ 0)
    (nz : ∀ z ∈ S,u z ≠ 0) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {R : Type} [CommRing R] [Nontrivial R] [Algebra K R] [Algebra k R] [IsScalarTower k K R] [Algebra.FiniteType K R]
    (e : Localization.Away (Ideal.Quotient.mk (vanishingIdeal K S) g) ≃ₐ[K] R)
    (r w : R) (et : Algebra.Etale R (Cover w))
    (hr : e (algebraMap _ _ M.phase) = r) (hw : e (algebraMap _ _ U.phase) = w) :
    ∃ C : TauCeti.Compactification (Spec.algebraMap K R), ∀ i,
      Module.finrank Coeff (M.signCompactModule U nz odd ι ψ i) =
        compactTowerRank C.j (signedTower (k:=k) r w et) ι ψ i := by
  let A := fourierComponentRing S
  let B := U.unitChart
  let L := Localization.Away (Ideal.Quotient.mk (vanishingIdeal K S) g)
  let loc := algebraMap A B
  let := U.unitChart_nontrivial nz
  let := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
  let ρ := U.unitToPrincipal g principal nz
  let f := e.toRingHom.comp ρ
  let t := sp f
  have sc (c : K) : f (algebraMap K B c) = algebraMap K R c := by
    change e (ρ (algebraMap K U.unitChart c)) = _
    rw [IsScalarTower.algebraMap_apply K A U.unitChart,U.unitToPrincipal_apply,
      ← IsScalarTower.algebraMap_apply K A L,e.commutes]
  have base : t ≫ Spec.algebraMap K B = Spec.algebraMap K R := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext sc))
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  let a := asIso (sp e.toRingHom) ≪≫ U.principalToUnitInterior g principal nz
  have fac : a.hom ≫ U.unitChartInterior.ι = t := by
    simp only [a,Iso.trans_hom,asIso_hom,Category.assoc,U.principalToUnitInterior_fac]
    rw [← Spec.map_comp]
    rfl
  let B₀ := U.unitCompactification odd
  let I := TauCeti.Compactification.ofHom (U.unitChartInterior.ι ≫ B₀.j) B₀.p (by rw [Category.assoc,B₀.obj.ι_π])
  let C := I.precomp a.hom (by rw [← Category.assoc,fac,base])
  let T := signedTower (k:=k) (loc M.phase) (loc U.phase) (U.unitChartEtale odd nz)
  have : LocallyOfFiniteType (Spec.algebraMap K R) := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI : IsNoetherian (Spec (.of R)) := { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap K R) }
  have tower := signedTower_baseChange (k:=k) f
    (fun c ↦ (sc (algebraMap k K c)).trans (IsScalarTower.algebraMap_apply k K R c).symm)
    (loc M.phase) (loc U.phase) r w
    ((congrArg e (U.unitToPrincipal_apply g principal nz _)).trans hr)
    ((congrArg e (U.unitToPrincipal_apply g principal nz _)).trans hw) (U.unitChartEtale odd nz) et
  have op : IsOpen U.unitChartLocus := (U.unitChartLocus_eq_basicOpen_of_principal g principal) ▸
    (PrimeSpectrum.basicOpen _).isOpen
  refine ⟨C,fun i ↦ ?_⟩
  let coords := Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) U.unitChartInterior.ι).symm
    (fourierCompactModuleFunctor I.j (Λ) i) ≪≫ compactOpenCoordinates a U.unitChartInterior.ι t fac I.j (Λ) i
  let spec := (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso (Functor.isoWhiskerLeft T coords))
  exact (M.signCompactOpenModel U nz odd op I ι ψ i ≪≫ spec).toLinearEquiv.finrank_eq.trans
    (compactTowerRank_congr C.j tower ι ψ i)

end DimensionGrowth.RegularTernaryCentre
