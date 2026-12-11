/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioScalarPublicGraph
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryLineCompactRank

/-! On the whole spatial affine plane the public polynomial rank is the
rank of its original signed integral compact tower with unit one. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality CubicRatio BettiPhaseGraph EllipticArtinSchreier KummerSign EtaleCompactSections
  ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
local notation "A" => Poly (K) 2
local notation "S" => Localization.Away (1:A)
local notation "loc" => algebraMap (A) (S)

/-- For every geometric polynomial, one compactification and its constant
quadratic unit compute all public ranks on the full affine plane. -/
theorem binaryPolynomial_scalarRanks (P : Poly (Alg k) 2) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) :
    ∃ (L : TauCeti.Compactification (Spec.algebraMap (K) (A))) (et : Algebra.Etale (A) (Cover (1:A))), ∀ q,
      referenceEtale.rank (geometricPolynomialPhase Set.univ P) ψ 0 q =
        compactTowerRank L.j (signedTower (k:=k) P 1 et) geometricCoefficientEmbedding ψ q := by
  let d : A := 1
  let Z := geometricPolynomialPhase (k:=k) Set.univ P
  let W : Chart (K) 2 := ⟨[],[]⟩
  have cx : complexity (Set.univ : Set (Vec (K) 2)) 3 :=
    ⟨by decide,[W],by simp,by simp [W,Chart.bounded],by simp [W,Chart.carrier]⟩
  obtain ⟨b,hb⟩ := geometricPolynomialPhase_bounded 2 3 P.totalDegree
  have size := hb k Set.univ P cx le_rfl
  have := Localization.Away.isDomain (show (1:A) ≠ 0 by exact one_ne_zero)
  let two (T : Type) [CommRing T] [Algebra (K) T] : IsUnit (2:T) := by
    simpa only [map_ofNat] using (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap (K) T)
  let e0 := IsLocalization.atOne (A) (S)
  let e : (S) ≃ₐ[K] (A) := e0.symm.restrictScalars (K)
  have h1 : e ((loc) 1) = 1 := by rw [map_one,map_one]
  have hr : e (chartFraction (1:A) P) = P := by
    have eq := chartFraction_equation (1:A) P
    rw [map_one,one_mul] at eq
    rw [eq]
    exact e0.symm.commutes P
  let et₀ := (cover_finiteEtale ((loc) 1) ((loc).isUnit_map isUnit_one) (two (S))).1
  let et := (cover_finiteEtale (1:A) isUnit_one (two (A))).1
  obtain ⟨C,rank⟩ := scalarPrincipal_publicRanks (1:A) P 1 one_ne_zero Z size 0
    (fun _ ↦ by simp [Z,geometricPolynomialPhase]) (fun x _ ↦ by rw [map_one,one_mul];rfl)
    (fun x _ ↦ (map_one (eval x)).symm) et₀ odd ψ
  let t := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  let E := asIso t
  let L := C.precomp E.hom (scalarMap_over (k:=k) e.toAlgHom)
  let cmp := signedTower_baseChange (k:=k) e.toRingHom (fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k (K) (S),IsScalarTower.algebraMap_apply k (K) (A)];exact e.commutes _) _ _ P 1 hr h1 et₀ et
  refine ⟨L,et,fun q ↦ (rank q).trans ?_⟩
  let h := compactChartDiagramIso E C.j (Integral k) _ _ cmp q
  exact ((ModuleCat.extendScalars (specialize k geometricCoefficientEmbedding ψ)).mapIso (lim.mapIso h)).toLinearEquiv.finrank_eq

end DimensionGrowth.RatioLeray
