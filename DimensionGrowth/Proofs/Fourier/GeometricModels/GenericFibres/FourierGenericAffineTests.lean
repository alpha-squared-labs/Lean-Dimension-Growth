/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericOrdinaryLocality
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.AlgebraicGeometry.ChowNoetherian.DenseAffineCover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-! Affine tests for the generic dimension induction in Deligne's
ordinary constructibility theorem. Both the base and the target may be
localized without increasing the generic fibre dimension. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]

private theorem dimension_over_open {X X' S S' : Scheme.{0}} [IsIntegral S] [IsIntegral S']
    (f : X ⟶ S) (g : X' ⟶ S') (u : X' ⟶ X) [IsImmersion u] (v : S' ⟶ S) [IsOpenImmersion v]
    (eq : g ≫ v = u ≫ f) :
    topologicalKrullDim (g.fiber (genericPoint S')) ≤ topologicalKrullDim (f.fiber (genericPoint S)) := by
  let a : (g ⁻¹' {genericPoint S'}) → (f ⁻¹' {genericPoint S}) := fun x ↦ ⟨u x.1, by
    change (u ≫ f) x.1 = genericPoint S
    rw [← eq, Scheme.Hom.comp_apply, show g x.1 = genericPoint S' from x.2, genericPoint_eq_of_isOpenImmersion]⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ (g.fiberHomeo _).isHomeomorph,
    IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo _).isHomeomorph]
  exact ((u.isEmbedding.isInducing.comp IsInducing.subtypeVal).codRestrict (fun x ↦ (a x).2)).topologicalKrullDim_le

/-- For the full immersion induction below any fixed dimension it suffices
to test an affine target over an affine integral base. The source can
be any quasi-compact immersed scheme, and one base open works in all degrees. -/
theorem genericOrdinaryImagesBelow_of_affineTests {n : ℕ}
    (test : ∀ {X Y S : Scheme.{0}} [IsIntegral S] [IsAffine S] [IsAffine Y]
      (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
      (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b]
      (j : X ⟶ Y) [IsImmersion j] [QuasiCompact j] (F : EtaleModules.{0,0} Λ X),
      IsConstructibleEtaleModule Λ F → topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) < n →
      HasGenericOrdinaryImages Λ b j F) : GenericOrdinaryImagesBelow k Λ n := by
  classical
  intro X Y S _ s _ _ b _ _ j _ _ F hc dim
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨_,⟨W,hB,rfl⟩,ηB,-⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint S)) isOpen_univ
  let B : S.Opens := W
  have : Nonempty B.toScheme := ⟨⟨_,ηB⟩⟩
  have : IsIntegral B.toScheme := isIntegral_of_isOpenImmersion B.ι
  have : IsAffine B.toScheme := hB
  let U := b ⁻¹ᵁ B
  let V := j ⁻¹ᵁ U
  let i := j ∣_ U
  let p := b ∣_ B
  have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace U.toScheme := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian U.toScheme := ⟨⟩
  have eq : (i ≫ p) ≫ B.ι = V.ι ≫ j ≫ b := by
    rw [Category.assoc,morphismRestrict_ι,← Category.assoc,morphismRestrict_ι,Category.assoc]
  have restricted := (dimension_over_open (j ≫ b) (i ≫ p) V.ι B.ι eq).trans_lt dim
  apply hasGenericOrdinaryImages_of_baseOpen Λ b j F B
  obtain ⟨t,_,aff,cov,-,-⟩ := exists_finite_dense_affine_open_cover (X := U.toScheme)
  apply hasGenericOrdinaryImages_of_targetCover Λ p i _ (fun a : t ↦ a.val)
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨O,ho,hx⟩ := cov x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨O,ho⟩,hx⟩
  · intro a
    let O := a.val
    have : IsAffine O.toScheme := aff _ a.property
    apply test (B.ι ≫ s) (O.ι ≫ p) (i ∣_ O) _
    · exact isConstructibleEtaleModule_etaleModuleInverseImage Λ _ _
        (isConstructibleEtaleModule_etaleModuleInverseImage Λ _ _ hc)
    · rw [← Category.assoc,morphismRestrict_ι,Category.assoc]
      exact (dimension_preimage_le (i ⁻¹ᵁ O).ι (i ≫ p) _).trans_lt restricted

end DimensionGrowth.Fourier
