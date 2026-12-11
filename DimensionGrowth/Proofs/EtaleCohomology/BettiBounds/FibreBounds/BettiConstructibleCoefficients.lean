/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientPullback
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoefficientFiniteness
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveStrata
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UliftFunctorSheafification

/-! A finite list of open tests on a Noetherian scheme detects
constructibility of the actual module sheaf in the Stacks coefficient
universe. The local models can be checked in the original universe. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleSiteComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable (R : Type) [CommRing R]
local notation "M₀" => ModuleCat.{0} R
local notation "M₁" => ModuleCat.{1} R
local notation "lift" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} R)

attribute [local instance] Deligne.smallEtaleModuleLift_preservesSheafification

/-- Raising the module universe commutes with the actual small inverse image. -/
@[no_expose] def liftedModuleInverseImage {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (lift Y) ⋙ etaleModuleInverseImage.{0,0} R f ≅ arithmeticPullback f M₀ ⋙ (lift X) := by
  let a := Scheme.AffineEtale.Spec Y
  let G := a ⋙ etaleBaseChange f
  let J := Scheme.AffineEtale.topology Y
  let K := X.smallEtaleTopology
  let U := ModuleCat.uliftFunctor.{1,0} R
  have : G.IsContinuous J K := Functor.isContinuous_comp a (etaleBaseChange f) J Y.smallEtaleTopology K
  have (F : Y.AffineEtaleᵒᵖ ⥤ M₀) : G.op.HasPointwiseLeftKanExtension F := fun z ↦ by
    have := hasColimitsOfShape_of_essentiallySmall.{0} (CostructuredArrow G.op z) (M₀)
    infer_instance
  let r₀ := a.sheafPushforwardContinuous M₀ J Y.smallEtaleTopology
  have (z : X.Etaleᵒᵖ) : PreservesColimitsOfShape (CostructuredArrow G.op z) U := by
    have := hasColimitsOfShape_of_essentiallySmall.{0} (CostructuredArrow G.op z) AddCommGrpCat.{0}
    exact ModuleCat.uliftFunctor_preservesColimitsOfShape R _
  let m := G.sheafPullbackConstructionSheafComposeMate M₀ J K U
  exact Functor.isoWhiskerLeft (lift Y) (affineSourceKanPullbackIso f M₁).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    (Iso.refl ((r₀ ⋙ sheafCompose J U) ⋙ _)) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (r₀) (asIso m) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (affineSourceKanPullbackIso f M₀) _

/-- A locally closed piece of a Noetherian scheme is the image of an
immersion in the same big site, also when the piece is empty. -/
private theorem immersionOfPiece (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    (S : Set X.obj) (lc : IsLocallyClosed S) :
    ∃ (Y : B.Scheme) (j : Y ⟶ X), IsImmersion (B.inclusion.map j) ∧
      Set.range (B.inclusion.map j).base = S := by
  obtain ⟨O,Z,op,cl,rfl⟩ := lc
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨Z,cl⟩ : TopologicalSpace.Closeds X.obj)
  let U := I.subschemeι ⁻¹ᵁ (⟨O,op⟩ : X.obj.Opens)
  let v := U.ι ≫ I.subschemeι
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    (IsPreimmersion.isEmbedding v).isInducing.noetherianSpace
  have : QuasiCompact v := quasiCompact_of_noetherianSpace_source v
  let Y := B.obj U.toScheme (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact v X.property)
  refine ⟨Y,ObjectProperty.homMk v,inferInstanceAs (IsImmersion v),?_⟩
  change Set.range (U.ι ≫ I.subschemeι).base = O ∩ Z
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Scheme.Opens.range_ι]
  change I.subschemeι '' (I.subschemeι ⁻¹' O) = _
  rw [Set.image_preimage_eq_inter_range,Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
  rfl

variable [IsNoetherianRing R]

/-- Sheaves which restrict to finite-type local systems or to zero on
the cells of finitely many open tests are constructible. -/
theorem openTests_constructible (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    (G : Sheaf X.obj.smallEtaleTopology M₀) (s : Finset X.obj.Opens)
    (localModels : ∀ {Y : Scheme.{0}} (f : Y ⟶ X.obj),
      (∀ O ∈ s, (∀ y, f y ∈ O) ∨ (∀ y, f y ∉ O)) →
      ((arithmeticPullback f M₀).obj G).IsLocallyConstantIn _ (ModuleCat.isFG R) ∨
        IsZero ((arithmeticPullback f M₀).obj G)) :
    IsBigSiteConstructibleEtaleModule B X R ((lift X.obj).obj G) := by
  classical
  have : TopologicalSpace.NoetherianSpace (B.inclusion.obj X) := inferInstanceAs (TopologicalSpace.NoetherianSpace X.obj)
  let cell (z : Finset X.obj.Opens) : Set X.obj :=
    (⋂ O ∈ z, (O : Set X.obj)) ∩ (⋂ O ∈ s \ z, (O : Set X.obj)ᶜ)
  have loc (z) : IsLocallyClosed (cell z) :=
    ⟨_,_,z.finite_toSet.isOpen_biInter (fun O _ ↦ O.isOpen),
      isClosed_iInter (fun O ↦ isClosed_iInter (fun _ ↦ O.isOpen.isClosed_compl)),rfl⟩
  choose Y j imm rng using fun z : s.powerset ↦ immersionOfPiece B X (cell z.val) (loc _)
  refine isConstructibleModuleSheaf_of_constructible_immersion_cover B X R _ Y j imm
    (fun z ↦ rng z ▸ isConstructible_of_isLocallyClosed (loc _)) ?_ ?_
  · apply (Set.eq_univ_of_forall _).symm
    intro x
    let z := s.filter (fun O ↦ x ∈ O)
    refine Set.mem_iUnion.mpr ⟨⟨z,Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩,?_⟩
    rw [rng]
    simp only [cell,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff]
    exact ⟨fun O h ↦ (Finset.mem_filter.mp h).2, fun O h hx ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,hx⟩)⟩
  · intro z
    let f := B.inclusion.map (j z)
    have mem (y : (Y z).obj) : f y ∈ cell z.val := rng z ▸ Set.mem_range_self y
    have dec (O) (hO : O ∈ s) : (∀ y, f y ∈ O) ∨ (∀ y, f y ∉ O) := by
      by_cases yes : O ∈ z.val
      · exact .inl fun y ↦ Set.mem_iInter₂.mp (mem y).1 O yes
      · exact .inr fun y ↦ Set.mem_iInter₂.mp (mem y).2 O (Finset.mem_sdiff.mpr ⟨hO,yes⟩)
    apply isConstructibleModuleSheaf_congr B R _ (etaleModulesToSmallEtalePullbackIso B R (j z) _)
    apply IsBigSiteConstructibleEtaleModule.of_iso B R ((liftedModuleInverseImage R f).app G).symm
    rcases localModels f dec with hg | zero
    · exact isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B (Y z) R _
        ((SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B (Y z) R _).2
          (Deligne.liftedModule_finiteTypeLocallyConstant _ R _ hg))
    · exact isConstructibleEtaleModule_of_isZero B R (Y z) ((lift (Y z).obj).map_isZero zero)

/-- A finite cut of a finite-type locally constant sheaf is constructible. -/
theorem finiteCut_constructible (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    (L : Sheaf X.obj.smallEtaleTopology M₀ ⥤ Sheaf X.obj.smallEtaleTopology M₀) (cut : FourierFiniteCut L)
    (F : Sheaf X.obj.smallEtaleTopology M₀) (lc : F.IsLocallyConstantIn _ (ModuleCat.isFG R)) :
    IsBigSiteConstructibleEtaleModule B X R ((lift X.obj).obj (L.obj F)) := by
  obtain ⟨s,hs⟩ := cut
  apply openTests_constructible R B X _ s
  intro Y f dec
  rcases hs f dec with on | off
  · exact .inl ((arithmeticPullback_locallyConstant M₀ f F lc).of_iso (on F).some.symm)
  · exact .inr (off F)

end DimensionGrowth.BettiPhaseGraph
