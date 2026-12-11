/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericDenseOpenImages
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseGenericComplexWindow
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericCompactification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.Homology.DerivedIndexing.Basic
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.AlgebraicGeometry.Duality.Compactification.CompositionData

/-! Passing from generic ordinary images for immersions to separated
finite-type maps and their composites, with all base restrictions taken
on a single open in every degree. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "H" S:arg h:arg => DerivedCategory.Plus.homologyFunctor (A S) h
local notation "Con" => IsConstructibleEtaleModule Λ

/-- A proper final map preserves generic constructibility of ordinary rows
on the original common base open by proper finiteness and Leray. -/
theorem genericOrdinaryImages_properComposite {X Z Y S : Scheme.{0}} [IsNoetherian Y]
    (b : Y ⟶ S) (π : Z ⟶ Y) [IsProper π] (j : X ⟶ Z) (F : A X)
    (good : HasGenericOrdinaryImages Λ (π ≫ b) j F) :
    HasGenericOrdinaryImages Λ b (j ≫ π) F := by
  obtain ⟨B,nb,rows⟩ := good
  let V := b ⁻¹ᵁ B
  let ZV := π ⁻¹ᵁ V
  let XV := j ⁻¹ᵁ ZV
  let jV := j ∣_ ZV
  let pV := π ∣_ V
  let L := (I XV.ι).obj F
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian V.toScheme := ⟨⟩
  let F₀ := (DerivedCategory.Plus.singleFunctor (A XV.toScheme) 0).obj L
  let M := (D jV).rightDerivedFunctorPlus.obj F₀
  have : F₀.IsGE 0 := inferInstanceAs (((DerivedCategory.Plus.singleFunctor (A XV.toScheme) 0).obj L).IsGE 0)
  have ge : M.IsGE 0 := (D jV).isGE_rightDerivedFunctorPlus_obj F₀ 0
  refine ⟨B,nb,fun q ↦ ?_⟩
  have sq := (isPullback_morphismRestrict (j ≫ π) V).flip
  rw [morphismRestrict_comp] at sq
  let cmp := openBaseChange_higherDirectImage Λ (j ≫ π) V.ι XV.ι (jV ≫ pV) sq F q ≪≫
    (Stacks.DerivedIndexing.rightDerivedIso (D (jV ≫ pV)) q).app L ≪≫
    (H V.toScheme (q:ℤ)).mapIso ((etaleModuleDerivedDirectImageComp.{0,0} Λ jV pV _ rfl).app F₀)
  apply (Con).prop_of_iso cmp.symm
  apply boundedBelow_directImage_cohomology_constructible Λ pV M 0 q ge
  intro h nonneg _ r _
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, (d:ℤ) = h := ⟨h.toNat,Int.toNat_of_nonneg nonneg⟩
  apply proper_higherDirectImage_constructible Λ pV
  let iso := openBaseChange_higherDirectImage Λ j ZV.ι XV.ι jV
    (isPullback_morphismRestrict j ZV).flip F d ≪≫ (Stacks.DerivedIndexing.rightDerivedIso (D jV) d).app L
  exact (Con).prop_of_iso iso (rows d)

/-- The generic ordinary-image induction for immersions extends to every
separated finite-type morphism whose source has the same generic fibre
dimension bound, by Nagata compactification over its original target. -/
theorem genericSeparatedImages_of_immersionInduction {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    {X Y S : Scheme.{0}} [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] (f : X ⟶ Y)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (F : A X) (c : (Con) F)
    (dim : topologicalKrullDim ((f ≫ b).fiber (genericPoint S)) < n) :
    HasGenericOrdinaryImages Λ b f F := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  obtain ⟨P,qc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  let j := P.immersion
  let π := P.toBase
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion P.immersion)
  have : QuasiCompact j := qc
  have : IsProper π := P.property.2
  have eq : j ≫ π = f := P.immersion_comp_toBase'
  rw [←eq]
  apply genericOrdinaryImages_properComposite Λ b π j F
  exact ih s (π ≫ b) j F c (by rwa [←Category.assoc,eq])

/-- For a separated map over an integral base, the lower generic-dimension
induction gives one open for the ordinary direct image of a bounded-below
complex in every degree up to the specified upper bound. -/
theorem genericSeparatedImages_complex_window {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    {X Y S : Scheme.{0}} [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] (f : X ⟶ Y)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (dim : topologicalKrullDim ((f ≫ b).fiber (genericPoint S)) < n)
    (M : DerivedCategory.Plus (A X)) (a N : ℤ) (ge : M.IsGE a)
    (rows : ∀ t : ℤ, a ≤ t → t ≤ N → (Con) ((H X t).obj M)) :
    ∃ B : S.Opens, (B : Set S).Nonempty ∧ ∀ i ≤ N,
      (Con) ((I (b ⁻¹ᵁ B).ι).obj ((H Y i).obj ((D f).rightDerivedFunctorPlus.obj M))) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  exact exists_generic_directImage_complex_window Λ b f M a N ge fun t lo hi ↦
    genericSeparatedImages_of_immersionInduction k Λ ih s b f _ (rows t lo hi) dim

/-- If the first map has constructible ordinary rows on its target, and
the intermediate scheme meets the lower generic-dimension bound, all rows
of the composite are constructible on a single open of the base. -/
theorem genericCompositeImages_of_constructibleRows [IsSepClosed k] [NeZero (2 : k)]
    {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n) (a : ℕ) (ann : ((2^a : ℕ) : Λ)=0)
    {X V S : Scheme.{0}} [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (g : V ⟶ S) [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    (f : X ⟶ V) [LocallyOfFiniteType f] [QuasiCompact f] (F : A X)
    (dim : topologicalKrullDim (g.fiber (genericPoint S)) < n)
    (rows : ∀ q : ℕ, (Con) (((D f).rightDerived q).obj F)) :
    HasGenericOrdinaryImages Λ (𝟙 S) (f ≫ g) F := by
  let F₀ := (DerivedCategory.Plus.singleFunctor (A X) 0).obj F
  let M := (D f).rightDerivedFunctorPlus.obj F₀
  have : F₀.IsGE 0 := inferInstanceAs (((DerivedCategory.Plus.singleFunctor (A X) 0).obj F).IsGE 0)
  obtain ⟨e,de⟩ := exists_sourceDimension_bound (f ≫ g ≫ s)
  obtain ⟨B,nb,good⟩ := genericSeparatedImages_complex_window k Λ ih s (𝟙 S) g
    (by rw [Category.comp_id]; exact dim) M 0 (e+e) ((D f).isGE_rightDerivedFunctorPlus_obj _ 0) (by
      intro t lo _
      obtain ⟨q,rfl⟩ : ∃ q : ℕ, (q:ℤ)=t := ⟨t.toNat,Int.toNat_of_nonneg lo⟩
      exact (Con).prop_of_iso ((Stacks.DerivedIndexing.rightDerivedIso (D f) q).app F) (rows q))
  refine ⟨B,nb,fun q ↦ ?_⟩
  by_cases low : q ≤ e+e
  · let cmp := (Stacks.DerivedIndexing.rightDerivedIso (D (f ≫ g)) q).app F ≪≫
      (H S (q:ℤ)).mapIso ((etaleModuleDerivedDirectImageComp.{0,0} Λ f g _ rfl).app F₀)
    exact (Con).prop_of_iso ((I ((𝟙 S) ⁻¹ᵁ B).ι).mapIso cmp.symm) (good q (by exact_mod_cast low))
  · have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
    have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
    have : IsNoetherian S := ⟨⟩
    have : (IsConstructibleEtaleModule (X := S) Λ).IsSerreClass := constructibleSerre Λ S
    apply isConstructibleEtaleModule_etaleModuleInverseImage
    exact (Con).prop_of_isZero (ordinaryModuleImage_zero_above_twice_dimension k Λ (f ≫ g)
      (f ≫ g ≫ s) e de a ann F q (lt_of_not_ge low))

/-- For a dominant two-stage factorization, generic finiteness in the two
smaller dimensions gives all ordinary rows on a dense open of the original
source. The base changes used for the first map are open immersions. -/
theorem genericCompositeImages_on_denseSourceOpen [IsSepClosed k] [NeZero (2 : k)]
    {m n : ℕ} (first : GenericOrdinaryImagesBelow k Λ m) (second : GenericOrdinaryImagesBelow k Λ n)
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) {X V S : Scheme.{0}} [IrreducibleSpace X]
    [IsIntegral V] [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (g : V ⟶ S) [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    (f : X ⟶ V) [IsDominant f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (F : A X) (c : (Con) F) (df : topologicalKrullDim (f.fiber (genericPoint V)) < m)
    (dg : topologicalKrullDim (g.fiber (genericPoint S)) < n) :
    ∃ O : X.Opens, Dense (O : Set X) ∧
      HasGenericOrdinaryImages Λ (𝟙 S) (O.ι ≫ f ≫ g) ((I O.ι).obj F) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian V := ⟨⟩
  obtain ⟨B,nb,rows⟩ := genericSeparatedImages_of_immersionInduction k Λ first (g ≫ s) (𝟙 V) f F c
    (by rw [Category.comp_id]; exact df)
  let O := f ⁻¹ᵁ B
  have ne : (O : Set X).Nonempty := by
    obtain ⟨_,⟨x,rfl⟩,inside⟩ := (show Dense (Set.range f.base) from (inferInstance : IsDominant f).denseRange).exists_mem_open B.isOpen nb
    exact ⟨x,inside⟩
  have : QuasiCompact B.ι := quasiCompact_of_noetherianSpace_source B.ι
  have small := (dimension_preimage_le B.ι g (genericPoint S)).trans_lt dg
  have good := genericCompositeImages_of_constructibleRows k Λ second a ann s (B.ι ≫ g)
    (f ∣_ B) ((I O.ι).obj F) small (fun q ↦ (Con).prop_of_iso
      (openBaseChange_higherDirectImage Λ f B.ι O.ι (f ∣_ B) (isPullback_morphismRestrict f B).flip F q) (rows q))
  refine ⟨O,O.isOpen.dense ne,?_⟩
  rwa [←Category.assoc,morphismRestrict_ι,Category.assoc] at good

/-- For a separated map to an integral affine base, a dense open in the
generic fibre suffices to recover all rows of the original map. Compactify
the map, apply the dense-open immersion induction, then push forward by
the proper projection. -/
theorem genericSeparatedImages_of_denseOpen_composite [IsSepClosed k] [NeZero (2 : k)]
    {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n) (a : ℕ) (ann : ((2^a : ℕ) : Λ)=0)
    {X S : Scheme.{0}} [IsIntegral S] [IsAffine S] (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (F : A X) (c : (Con) F) (O : X.Opens)
    (dim : topologicalKrullDim (f.fiber (genericPoint S)) ≤ n)
    (dense : Dense (Subtype.val ⁻¹' (O : Set X) : Set (f ⁻¹' {genericPoint S})))
    (onOpen : HasGenericOrdinaryImages Λ (𝟙 S) (O.ι ≫ f) ((I O.ι).obj F)) :
    HasGenericOrdinaryImages Λ (𝟙 S) f F := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian S := ⟨⟩
  obtain ⟨P,qc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  let j := P.immersion
  let π := P.toBase
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion P.immersion)
  have : QuasiCompact j := qc
  have : IsProper π := P.property.2
  have eq : j ≫ π = f := P.immersion_comp_toBase'
  obtain ⟨B,nb,rows⟩ := onOpen
  rw [←eq]
  apply genericOrdinaryImages_properComposite Λ (𝟙 S) π j F
  rw [Category.comp_id]
  apply genericOrdinaryImages_of_denseOpen_composite k Λ ih a ann s π j F c O
    (eq.symm ▸ dim) (eq.symm ▸ dense) B nb
  rw [eq]
  exact rows

end DimensionGrowth.Fourier
