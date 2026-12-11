/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCriticalOrderLissity
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricSectionRankTests
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCriticalOrderLissity
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks

/-! Transport of the original integral compact ranks along a connected base
on which the selected finite-order row is lisse. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.RatioLeray
open DimensionGrowth.Fourier EndpointOrthogonality BettiPhaseGraph EllipticArtinSchreier KummerSign EtaleCompactSections
  EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (et : Algebra.Etale A (Cover u))
  (B : BigEtaleSite.{0}) (Y : B.Scheme) (f : Spec (.of A) ⟶ Y.obj)
  [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f] (J : TauCeti.Compactification f)
local notation "C" => stacksCompactification J
local notation "rank" z:arg i:arg => geometricSignedFibreRank ι u et r B Y f (C) ψ z i
local notation "O" => ↥(characterOrder ι ψ)
local notation "sign" => (extendCoeff (Spec (.of A)) (characterOrderMap ι ψ).toRingHom).obj (signSheaf u et (Integral k))
local notation "raw" => orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight (sign)

omit [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f] in
/-- A single étale path compares the entire integral inverse systems,
hence the original rational compact fibre ranks agree. -/
theorem signedRowLisse_fibreRanks [ConnectedSpace Y.obj] (q : ℕ)
    (loc : signedRowLisse J ι ψ r u et q) (x y : GeometricPoint Y.obj) : rank x q = rank y q := by
  let e := 𝟙 Y.obj
  have h := signedStratum_fibreOrderRank_eq ι ψ u et r B Y f (C) Y e (q:ℤ) (fun n ↦ by
    let I := (Ideal.span ({(2:O)} : Set (O)))^(n+1)
    let Λ := characterOrderLevel ι ψ (n+1)
    let H := signedOrderCompactCohomology u et r B Y f (C) ι ψ n q
    let c := (compactHigher_lift J (O) q).app ((raw).obj (Opposite.op (n+1))) ≪≫
      signedPrecision_compactIso ι ψ u et r B Y f (C) n q
    have hH := (Stacks.ModuleSheaf.isFiniteTypeLocallyConstantModuleSheaf_restrictQuotientScalars_iff.{0,0,1,0}
      Y.obj.smallEtaleTopology (O) I H).mp (isFiniteTypeLocallyConstant_congr _ _ c (loc n))
    exact isFiniteTypeLocallyConstant_congr _ _ ((etaleModuleInverseImageIdIso.{0,0} Λ Y.obj).app H).symm hH) x y
  change rank (x.map e) q = rank (y.map e) q at h
  have idpt (a : GeometricPoint Y.obj) : a.map e = a :=
    congrArg (fun t ↦ (⟨a.residueField,t⟩ : GeometricPoint Y.obj)) (Category.comp_id a.hom)
  simpa only [idpt] using h

/-- The geometric rank on a specified Cartesian affine fibre is the
original signed compact rank for any compactification of that fibre. -/
theorem geometricRank_onCartesianFibre {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
    [CompactSpace Z] [QuasiSeparatedSpace Z] {t : Z ⟶ Spec (.of A)} {p : Z ⟶ Spec (.of K)}
    {s : Spec (.of K) ⟶ Y.obj} [IsSeparated p] [LocallyOfFiniteType p] (sq : IsPullback t p f s)
    (L : TauCeti.Compactification p) (odd : ringChar k ≠ 2) (q : ℕ) :
    rank (⟨K,s⟩) q = compactTowerRank L.j ((signedTower (k:=k) r u et) ⋙ arithmeticPullback t
      (ModuleCat.{0} (Integral k))) ι ψ q := by
  let z : GeometricPoint Y.obj := ⟨K,s⟩
  let jp : CompactificationOf (Over.mk (𝟙 (Spec (.of K)))) := IsCofiltered.nonempty.some
  let L' := TauCeti.Compactification.ofHom L.j L.p (f:=p ≫ 𝟙 _) (L.obj.ι_π.trans (Category.comp_id p).symm)
  exact (signedDirectImagePointRank_eq_geometricFibre ι u et r B Y f (C) ψ z jp q).symm.trans
    (signedDirectImageSectionRank_eq_compactTowerRank ι ψ r u et f (C) s (𝟙 _) jp sq L' odd q)

end DimensionGrowth.RatioLeray
