/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSmoothLineAmplitude
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSmoothLineCoordinates
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularPublicRanks

/-! The original smooth ternary rank bound and the public `Claim.cubicRatio` inference
from `Claim.fourierSupport` and `Claim.detectTopWeight` on the reference étale realization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.CubicRatio
open RatioChart RatioLeray WeilDeformation BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections
  EtaleCompactSections.ParameterProjectiveLine EtaleLinearHom EndpointOrthogonality ArtinSchreierTwist.FiniteCoefficients FourierConstructibleCurve KummerSign
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable {k : Type} [Field k] [Fintype k] (P : Poly k 3) (hom : P.IsHomogeneous 3)
  (U : k) (unit : U ≠ 0) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
local notation "K" => Alg k
local notation "u" => algebraMap k (K) U
local notation "D" => spatialRatioDenominator (K) 3
local notation "O" => Localization.Away (D)
local notation "S" => RatioChart.Chart (denom (u) false)
local notation "A" => Poly (S) 3

include hom unit nt in
/-- For a geometrically smooth ternary cubic, every geometric ratio
frequency has zero public compact rank in degree six and higher. -/
theorem smoothTernary_rankCutoff (smooth : singularCone (geometric P) ⊆ {0}) (prime : 3 < ringChar k)
    (w : Vec (Alg k) 4) (d : ℕ) (high : 6 ≤ d) : referenceEtale.rank (ratioPhase P U) ψ w d = 0 := by
  have odd : ringChar k ≠ 2 := by omega
  have tame : Nat.Coprime 3 (ringChar k) :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) (CharP.char_is_prime k (ringChar k))).mpr (by omega)
  let : IsDomain (O) := Localization.Away.isDomain (spatialRatioDenominator_ne_zero (k:=k) (m:=3))
  let : IsDomain (S) := Localization.Away.isDomain (denominator_ne_zero (u) false)
  obtain ⟨e,v,coeff⟩ := spatialRatio_smoothLineCoordinates 3 P hom U unit
  let r := chartFraction (D) (spatialRatioNumerator P U w)
  let F := e r
  obtain ⟨deg,lead⟩ := coeff w
  have good := familyCoefficients_mapsTo_smooth k (m:=2) (d:=2) F deg (geometric P) (hom.map _) smooth v lead
  obtain ⟨J,et,ranks⟩ := spatialRatio_compactRanks P hom.totalDegree_le U w odd ψ
  let t := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  let I := asIso t
  let C := J.precomp I.hom (scalarMap_over (k:=k) e.toAlgHom)
  have two : IsUnit (2:K) := (Deligne.geometricTwo_neZero odd).out.isUnit
  have twoA : IsUnit (2:A) := by simpa only [map_ofNat] using two.map (algebraMap (K) (A))
  let et' := (cover_finiteEtale (1:A) isUnit_one twoA).1
  have : Algebra.FiniteType (K) (O) := Algebra.FiniteType.trans («S»:=Poly (K) 4) inferInstance inferInstance
  have : Algebra.FiniteType (K) (A) := Algebra.FiniteType.equiv inferInstance e
  have : LocallyOfFiniteType (Spec.algebraMap (K) (A)) := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  let : IsNoetherian (Spec (.of (A))) := { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap (K) (A)) }
  let cmp := signedTower_baseChange (k:=k) e.toRingHom (fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k (K) (O)]
    exact e.commutes _) r 1 F 1 rfl (map_one e) et et'
  have change := compactChartDiagramIso I J.j (Integral k) _ _ cmp d
  rw [ranks]
  apply Eq.trans (((ModuleCat.extendScalars (specialize k geometricCoefficientEmbedding ψ)).mapIso
    (lim.mapIso change)).toLinearEquiv.finrank_eq)
  let B := BigEtaleSite.ofSet (∅ : Set Scheme.{0})
  obtain ⟨o⟩ := nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)
  have : Algebra.FiniteType (K) (S) := Algebra.FiniteType.trans («S»:=Polynomial (K)) inferInstance inferInstance
  let D₁ := denom (u) false
  let T := parameterCompactification (K) D₁
  have base : parameterStructure D₁ = Spec.algebraMap (K) (S) := by
    rw [parameterStructure,parameterInclusion,←Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ (IsScalarTower.algebraMap_apply (K) (Polynomial (K)) (S) x).symm)
  let T' := TauCeti.Compactification.ofHom T.j T.p (T.obj.ι_π.trans base)
  have dim : topologicalKrullDim (stacksCompactification T').space ≤ 1 := (lineDimension (K)).le
  apply compactRank_of_positivePhase geometricCoefficientEmbedding ψ odd B o F C et' two d
  intro n
  exact smoothTernary_lineCompactZero geometricCoefficientEmbedding ψ odd tame nt n B o F deg good
    (stacksCompactification T') dim (stacksCompactification C) d high

/-- The cubic ratio bound for the reference ranks follows from Fourier support and top-weight
detection. -/
theorem cubicRatio_reference (fourier : Claim.fourierSupport referenceEtale)
    (detect : Claim.detectTopWeight referenceEtale) : Claim.cubicRatio referenceEtale := by
  apply cubicRatio_of_smoothTernaryCutoff fourier detect 3
  intro k _ _ prime P U ψ unit nt hom _ _ smooth w d high
  exact smoothTernary_rankCutoff P hom U unit ψ nt smooth prime w d high

end DimensionGrowth.CubicRatio
