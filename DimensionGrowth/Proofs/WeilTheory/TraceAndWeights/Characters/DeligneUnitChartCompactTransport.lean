/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedFibreJointProjector
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactChartReduction

/-! Transport the simultaneous deck character through an isomorphism of
affine charts. One compactification works for every cohomological degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Localizing at a unit gives an inverse to the localization map over
the original ground field. Both parameters are sent back to their original values. -/
theorem inverseUnitLocalization {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (s : R) (unit : IsUnit s) :
    ∃ e : Localization.Away s ≃ₐ[F] R, ∀ r : R, e (algebraMap R (Localization.Away s) r) = r := by
  let f := IsLocalization.atUnits R (Submonoid.powers s) (S := Localization.Away s) (Submonoid.powers_le.mpr unit)
  let a : R ≃ₐ[F] Localization.Away s := AlgEquiv.ofBijective
    (IsScalarTower.toAlgHom F R (Localization.Away s)) f.bijective
  exact ⟨a.symm,a.symm_apply_apply⟩

private theorem compactSheafIso_of_chartIso {Ω : Type} [Field Ω] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (.of Ω)) (J : CompactificationOf (Over.mk f)) (a : Y ⟶ X) [IsIso a]
    (v : Y ⟶ Spec (.of Ω)) (hbase : a ≫ f = v) :
    ∃ K : CompactificationOf (Over.mk v), ∀ i : ℤ, Nonempty
      (compactSupportSheafCohomology ℤ_[2] f J Ω i ≅ etaleModuleInverseImage.{0,0} ℤ_[2] a ⋙
        compactSupportSheafCohomology ℤ_[2] v K Ω i) := by
  subst v
  exact ⟨J.restrictOpen a, fun i ↦ ⟨(compactSupportSheafCohomologyInverseImageIsoOfIsIso ℤ_[2] f J Ω i a).symm⟩⟩

theorem weightedDeckFixedSpace_finrank_of_iso {Q F I : Type} [Field Q] [Field F]
    (f : Q →+* F) {V W : ModuleCat.{1} Q} (T : I → (V ⟶ V)) (U : I → (W ⟶ W))
    (c : I → F) (e : V ≅ W) (deck : ∀ i, T i ≫ e.hom = e.hom ≫ U i) :
    Module.finrank F (weightedDeckFixedSpace f V T c) =
      Module.finrank F (weightedDeckFixedSpace f W U c) := by
  let L := ModuleCat.extendScalars.{0,0,1} f
  let a := (L.mapIso e).toLinearEquiv
  have comm (i) (x : L.obj V) : a ((L.map (T i)) x) = (L.map (U i)) (a x) :=
    ConcreteCategory.congr_hom ((L.map_comp _ _).symm.trans ((congrArg L.map (deck i)).trans (L.map_comp _ _))) x
  apply LinearEquiv.finrank_eq (a.ofSubmodules _ _ ?_)
  ext y
  obtain ⟨x,rfl⟩ := a.surjective y
  rw [Submodule.mem_map_equiv,a.symm_apply_apply]
  simp only [weightedDeckFixedSpace,Submodule.mem_iInf,LinearMap.mem_fixedSubmodule_iff]
  change (∀ i, c i • (L.map (T i)) x = x) ↔ ∀ i, c i • (L.map (U i)) (a x) = a x
  constructor
  · intro h i
    simpa only [map_smul,comm] using congrArg a (h i)
  · intro h i
    apply a.injective
    rw [map_smul,comm,h i]

variable {k Ω R S : Type} [Field k] [Fintype k] [Field Ω] [CommRing R] [CommRing S]
    [Algebra Ω R] [Algebra Ω S] [Algebra k R] [Algebra k S]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

theorem arithmeticCharacterRanks_of_chartIso (e : R ≃ₐ[Ω] S)
    (scalars : ∀ c : k, e (algebraMap k R c) = algebraMap k S c)
    (r s : R) (u v : S) (hr : e r = u) (hs : e s = v)
    (J : CompactificationOf (Over.mk (Spec.algebraMap Ω R))) :
    ∃ K : CompactificationOf (Over.mk (Spec.algebraMap Ω S)), ∀ i : ℤ,
      Module.finrank (characterCoefficientField ι ψ) (arithmeticCharacterFieldSpace ι ψ r s J i) =
        Module.finrank (characterCoefficientField ι ψ) (arithmeticCharacterFieldSpace ι ψ u v K i) := by
  let a := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso a := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))
  have hbase : a ≫ Spec.algebraMap Ω R = Spec.algebraMap Ω S := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))
  obtain ⟨K,coh⟩ := compactSheafIso_of_chartIso _ J a _ hbase
  refine ⟨K,fun i ↦ ?_⟩
  obtain ⟨t,deck⟩ := deckRationalComparisonOfCompactPullback e.toRingHom r s u v hr hs scalars J K 2 i (coh i).some
  exact weightedDeckFixedSpace_finrank_of_iso _ _ _ _ t deck

theorem tensorProjectorRank_eq_characterFieldSpace [IsSepClosed Ω] [Nontrivial R]
    (r s : R) (unit : IsUnit s) (two : IsUnit (2 : R))
    (J : CompactificationOf (Over.mk (Spec.algebraMap Ω R))) (i : ℕ) :
    Module.finrank (characterCoefficientField ι ψ) (LinearMap.range (orderTensorProjector r s unit two ι ψ J i)) =
      Module.finrank (characterCoefficientField ι ψ) (arithmeticCharacterFieldSpace ι ψ r s J (i : ℤ)) := by
  rw [← orderSheetRank_eq_tensorProjector,orderSheetRank_eq_valueProjector,
    ← absoluteOrderRank_eq_valueProjector,← arithmeticOrderRank_eq_absoluteProjector,
    ← arithmeticDeckRank_eq_orderProjector,characterFieldDeckProjector_range]
  rfl

end DimensionGrowth.Deligne
