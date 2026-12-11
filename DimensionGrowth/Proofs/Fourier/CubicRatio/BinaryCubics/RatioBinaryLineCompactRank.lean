/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryLineCoordinates

/-! Transport the original binary compact diagram to the affine plane
over the first ratio curve, with all the transition maps of its signed tower. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioLeray BettiPhaseGraph EtaleCompactSections EtaleLinearHom EndpointOrthogonality
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients FourierConstructibleCurve KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Compact cohomology of any full coefficient diagram under an isomorphism
of its open source. Naturality retains all original transition morphisms. -/
def compactChartDiagramIso {V W X : Scheme.{0}} (e : W ≅ V) (j : V ⟶ X) [IsOpenImmersion j]
    (Λ : Type) [CommRing Λ] (T : ℕᵒᵖ ⥤ ModSheaf V Λ) (F : ℕᵒᵖ ⥤ ModSheaf W Λ)
    (compare : T ⋙ arithmeticPullback e.hom (ModuleCat.{0} Λ) ≅ F) (i : ℕ) :
    T ⋙ fourierCompactModuleFunctor j Λ i ≅ F ⋙ fourierCompactModuleFunctor (e.hom ≫ j) Λ i := by
  let η := (extensionByZeroAdjunction (R := Λ) e.hom).counit
  have (G : ModSheaf V Λ) : IsIso (η.app G) := extensionByZeroCounit_isIso_of_boundary e.hom G
    (fun x hx ↦ (hx ⟨e.inv x, by change (e.inv ≫ e.hom) x = x; rw [e.inv_hom_id]; rfl⟩).elim)
  have := NatIso.isIso_of_isIso_app η
  let back : arithmeticPullback e.hom (ModuleCat.{0} Λ) ⋙ extensionByZero e.hom Λ ≅ 𝟭 _ :=
    Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (ModuleCat.{0} Λ) e.hom) _ ≪≫ asIso η
  let step := Functor.isoWhiskerLeft T back.symm
  exact Functor.isoWhiskerRight (Functor.isoWhiskerRight step (extensionByZero j Λ) ≪≫
    Functor.isoWhiskerLeft (T ⋙ arithmeticPullback e.hom (ModuleCat.{0} Λ)) (compactOpenExtensionComp e.hom j Λ) ≪≫
    Functor.isoWhiskerRight compare (extensionByZero (e.hom ≫ j) Λ)) (fourierModuleCohomologyFunctor X Λ i)

variable {k : Type} [Field k] [Fintype k] (P : Poly k 2) (u : k) (nz : u ≠ 0) (w : Vec (Alg k) 3)
local notation "K" => Alg k
local notation "U" => algebraMap k (Alg k) u
local notation "hu" => (map_ne_zero (algebraMap k (Alg k))).mpr nz
local notation "B" => Poly (ratioTorusSource (U) false) 2
local notation "D" => (X (2 : Fin 3) * (1-X 2) : Poly (Alg k) 3)
local notation "R" => Localization.Away (D)
local notation "phase" => binaryLinePhase (U) (geometric P) w
local notation "orig" => chartFraction (D) (liftedBinaryNumerator P u w)
local notation "lineBase" => ((algebraMap (Alg k) (B)).comp (algebraMap k (Alg k))).toAlgebra
attribute [local instance] binarySpatialDomain

/-- The public `Claim.cubicRatio` rank in every degree is the compact rank of the actual
relative plane over `λρ(1−ρ)=U`, with the original additive frequency. -/
theorem binaryLine_compactRanks (deg : P.totalDegree ≤ 3) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) :
    letI := lineBase
    letI := ratioTorusSource_domain (U) (hu) (Deligne.geometricTwo_neZero odd).out false
    ∃ (C : TauCeti.Compactification (Spec.algebraMap K (B))) (et : Algebra.Etale (B) (Cover (1:B))), ∀ i,
      referenceEtale.rank (ratioPhase P u) ψ w i = compactTowerRank C.j (signedTower (k:=k) (phase) 1 et) geometricCoefficientEmbedding ψ i := by
  let := lineBase
  let := ratioTorusSource_domain (U) (hu) (Deligne.geometricTwo_neZero odd).out false
  let e := binaryLineChartEquiv (U) (hu)
  let t := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  let E := asIso t
  obtain ⟨C,et,rank⟩ := binaryOriginal_compactRanks P deg u w odd ψ
  let J := C.precomp E.hom (scalarMap_over (k:=k) e.toAlgHom)
  have two : IsUnit (2:B) := by simpa only [map_ofNat] using
    (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap K (B))
  let et' := (cover_finiteEtale (1:B) isUnit_one two).1
  have : Algebra.FiniteType K (R) := Algebra.FiniteType.trans (S:=Poly K 3) inferInstance inferInstance
  have : Algebra.FiniteType K (B) := Algebra.FiniteType.equiv inferInstance e
  have : LocallyOfFiniteType (Spec.algebraMap K (B)) := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  let : IsNoetherian (Spec (.of (B))) := { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap K (B)) }
  let cmp := signedTower_baseChange (k:=k) e.toRingHom (fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k K (R)]; exact e.commutes _) (orig) 1 (phase) 1
      (binaryLineChartEquiv_phase P u nz w) (map_one e) et et'
  refine ⟨J,et',fun i ↦ (rank i).trans ?_⟩
  let diagram := compactChartDiagramIso E C.j (Integral k) _ _ cmp i
  exact ((ModuleCat.extendScalars (specialize k geometricCoefficientEmbedding ψ)).mapIso (lim.mapIso diagram)).toLinearEquiv.finrank_eq

end DimensionGrowth.CubicRatio
