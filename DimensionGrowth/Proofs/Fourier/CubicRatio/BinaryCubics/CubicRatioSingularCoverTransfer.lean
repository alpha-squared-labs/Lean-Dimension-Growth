/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularSquareCover
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiProjectMultiplierCohomology
import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualTorsorDescent
import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalCoverOpen

/-! The original ratio chart is dominated by the conic with degree two.
At dyadic precision the compact trace still composes with pullback to
multiplication by two, uniformly in the exponent. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.CubicRatio
open RatioChart BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem compactTransfer_zero_of_cover {Λ : Type} [CommRing Λ] [Finite Λ]
    {X Y S : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S]
    (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (v : Y ⟶ X) [IsFinite v] [Etale v]
    (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d]
    (J : CompactificationOf (Over.mk (v ≫ f))) (F : EtaleModules.{0,0} Λ X) (q : ℤ)
    (zero : IsZero ((multiplierCompactDegree Λ (v ≫ f) J q).obj ((etaleModuleInverseImage.{0,0} Λ v).obj F))) :
    d • 𝟙 ((multiplierCompactDegree Λ f j q).obj F) = 0 := by
  let G := (etaleModuleInverseImage.{0,0} Λ v).obj F
  let C := (DerivedCategory.Plus.singleFunctor _ 0).obj G
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ S) q
  let Φ := multiplierCompactDegree Λ f j q
  have : Φ.Additive := by dsimp [Φ,multiplierCompactDegree]; infer_instance
  obtain ⟨r,hr⟩ := exists_etaleModule_unit_comp_eq_nsmul_of_finiteEtale Λ v d F
  let cmp := (derivedLowerShriekCompDirectImageIsoOfIsFinite Λ v f j J).app ⟨C,isTorsionPlus_of_finite Λ _ C⟩
  obtain ⟨single⟩ := nonempty_derivedDirectImage_singleFunctor_iso_of_isIntegralHom v Λ G
  have z : IsZero (Φ.obj ((etaleModuleDirectImage.{0,0} Λ v).obj G)) :=
    zero.of_iso (H.mapIso (cmp ≪≫ (derivedLowerShriek.{0,0} f j Λ).mapIso single)).symm
  change d • 𝟙 (Φ.obj F) = 0
  calc
    d • 𝟙 (Φ.obj F) = d • Φ.map (𝟙 F) := congrArg (d • ·) (Φ.map_id F).symm
    _ = Φ.map (d • 𝟙 F) := Φ.map_nsmul.symm
    _ = Φ.map ((etaleModuleInverseImageAdj.{0,0} Λ v).unit.app F) ≫ Φ.map r :=
      (congrArg Φ.map hr.symm).trans (Φ.map_comp _ _)
    _ = 0 := by rw [z.eq_of_src (Φ.map r) 0,comp_zero]

variable {K : Type} [Field K] (U : K) (u : U ≠ 0) (odd : (2:K)≠0)
local notation "A" => RatioChart.Chart (denom U false)
local notation "W" => KummerSign.Cover ((singularConicRadicand U u):(A))
local notation "coverπ" => Spec.algebraMap (A) (W)

include odd in
/-- On every base change of the original ratio line, vanishing of the
pulled-back compact row on the conic kills twice the original row.
The annihilator is independent of the finite coefficient precision. -/
theorem singularConic_coverCompactTransfer {Λ : Type} [CommRing Λ] [Finite Λ]
    {X Y S : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S]
    (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (e : Y ⟶ X)
    {h : X ⟶ Spec (.of (A))} {l : Y ⟶ Spec (.of (W))} (pb : IsPullback l e (coverπ) h)
    (J : CompactificationOf (Over.mk (e ≫ f))) (F : EtaleModules.{0,0} Λ X) (q : ℤ)
    (zero : IsZero ((multiplierCompactDegree Λ (e ≫ f) J q).obj ((etaleModuleInverseImage.{0,0} Λ e).obj F))) :
    (2:ℕ) • 𝟙 ((multiplierCompactDegree Λ f j q).obj F) = 0 := by
  obtain ⟨et,⟨b⟩⟩ := singularConicCover_finiteEtale U u odd
  have : IsFinite (coverπ) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (Module.Finite.of_basis b))
  have : Etale (coverπ) := (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr (RingHom.etale_algebraMap.mpr et)
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (coverπ) 2 :=
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module _ _ _).mpr (Module.isFiniteLocallyFreeOfRank_of_basis b)
  have : IsFinite e := MorphismProperty.of_isPullback (P:=@IsFinite) pb inferInstance
  have : Etale e := MorphismProperty.of_isPullback (P:=@Etale) pb inferInstance
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank e 2 := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback pb
  exact compactTransfer_zero_of_cover f j e 2 J F q zero

end DimensionGrowth.CubicRatio
