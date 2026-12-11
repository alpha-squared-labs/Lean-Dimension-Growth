/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothConstantImages
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericAffineTests
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericOrdinaryLocality
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.CohenMacaulayRelativeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFlat
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedRelativeDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformFiniteStalks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! Shrinking the parameter base and separating the connected components
reduces the smooth lisse tests to integral varieties of fixed dimensions.
The relative dimension function is locally constant by Stacks Project,
Tag 02NM. For relative dimension zero, Tag 03I1 gives a finite map on a
dense open of the base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S

/-- Positive-dimensional tests on integral smooth varieties. The relative
dimensions of the map, the parameter base over the field and the source
over the field are specified simultaneously. -/
@[expose] def PureSmoothOrdinaryImagesFor (P : (T : Scheme.{0}) → A T → Prop) (n : ℕ) : Prop :=
  ∀ {X S : Scheme.{0}} [IsIntegral X] [IsIntegral S] [IsAffine S]
    (r d : ℕ), 0 < r → r ≤ n → ∀ (s : S ⟶ Spec (.of k))
    [SmoothOfRelativeDimension d s] [QuasiCompact s] (f : X ⟶ S)
    [SmoothOfRelativeDimension r f] [SmoothOfRelativeDimension (r + d) (f ≫ s)]
    [IsSeparated f] [QuasiCompact f] (F : A X),
    P X F → HasGenericOrdinaryImages Λ (𝟙 S) f F

/-- The fixed positive-dimensional tests with lisse finite-type coefficients. -/
abbrev PureSmoothLisseOrdinaryImagesThrough (n : ℕ) : Prop :=
  PureSmoothOrdinaryImagesFor k Λ (fun T ↦ Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ T.smallEtaleTopology) n

/-- A connected source smooth over an irreducible parameter space has a
single relative dimension bounded by any upper bound for its generic fibre. -/
theorem exists_pureSmoothDimension_le_of_genericFiber {X S : Scheme.{0}}
    [ConnectedSpace X] [IrreducibleSpace S] (f : X ⟶ S) [Smooth f] {n : ℕ}
    (bound : topologicalKrullDim (f.fiber (genericPoint S)) ≤ n) :
    ∃ r : ℕ, r ≤ n ∧ SmoothOfRelativeDimension r f := by
  let d := relativeDimensionFunction f (isCohenMacaulay_fiber_of_smooth f)
  have : UniversallyOpen f := UniversallyOpen.of_flat f
  have : Nonempty X := ConnectedSpace.toNonempty
  have mem : genericPoint S ∈ Set.range f := ((genericPoint_spec S).mem_open_set_iff
    f.isOpenMap.isOpen_range).mpr (by simpa only [Set.univ_inter] using Set.range_nonempty f)
  obtain ⟨x,hx⟩ := mem
  let r := d x
  have pure : SmoothOfRelativeDimension r f :=
    Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f r fun y ↦
      (relativeDimensionFunction_apply f _ y).trans
        (congrArg (fun a : ℕ ↦ (a : WithBot ℕ∞)) (d.isLocallyConstant.apply_eq_of_preconnectedSpace y x))
  let z := (f.fiberHomeo _).symm ⟨x,hx⟩
  have hr := (topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension f r _ z).symm.trans_le
    ((topologicalKrullDimAt_le_topologicalKrullDim z).trans bound)
  exact ⟨r,by exact_mod_cast hr,pure⟩

/-- A quasi-compact quasi-finite morphism has generically constructible
ordinary higher images for every constructible input and finite coefficient ring. -/
theorem genericOrdinaryImages_of_quasiFinite {X S : Scheme.{0}} [IsIntegral S] [IsNoetherian S]
    (f : X ⟶ S) [LocallyOfFiniteType f] [LocallyQuasiFinite f] [QuasiCompact f]
    (F : A X) (hc : IsConstructibleEtaleModule Λ F) : HasGenericOrdinaryImages Λ (𝟙 S) f F := by
  obtain ⟨B,dense,fin⟩ := exists_dense_open_isFinite_of_quasiFinite f
  have : IsLocallyNoetherian S := IsNoetherian.toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace B.toScheme := B.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian B.toScheme := ⟨⟩
  refine ⟨B,dense.nonempty,fun q ↦ ?_⟩
  change IsConstructibleEtaleModule Λ ((I B.ι).obj (((D f).rightDerived q).obj F))
  exact (IsConstructibleEtaleModule Λ).prop_of_iso (openBaseChange_higherDirectImage Λ f
    B.ι (f ⁻¹ᵁ B).ι (f ∣_ B) (isPullback_morphismRestrict f B).flip F q).symm
    (proper_higherDirectImage_constructible Λ (f ∣_ B) _
      (isConstructibleEtaleModule_etaleModuleInverseImage Λ (f ⁻¹ᵁ B).ι F hc) q)

private theorem genericOrdinaryImages_of_purePieces [PerfectField k] {n : ℕ}
    (P : (T : Scheme.{0}) → A T → Prop)
    (pull : ∀ {T U : Scheme.{0}} (a : T ⟶ U) (L : A U), P U L → P T ((I a).obj L))
    (con : ∀ {T : Scheme.{0}} (L : A T), P T L → IsConstructibleEtaleModule Λ L)
    (test : PureSmoothOrdinaryImagesFor k Λ P n) {X S : Scheme.{0}} [IsIntegral S] [IsAffine S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (f : X ⟶ S) [Smooth f] [IsSeparated f] [QuasiCompact f] (F : A X) (loc : P X F)
    (bound : topologicalKrullDim (f.fiber (genericPoint S)) ≤ n) : HasGenericOrdinaryImages Λ (𝟙 S) f F := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨x,hx⟩ := s.dense_smoothLocus_of_perfectField.nonempty
  obtain ⟨_,⟨W,aff,rfl⟩,mem,sub⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hx s.smoothLocus.isOpen
  let B : S.Opens := W
  have : Nonempty B.toScheme := ⟨⟨x,mem⟩⟩
  have : IsIntegral B.toScheme := isIntegral_of_isOpenImmersion B.ι
  have : IsAffine B.toScheme := aff
  have : IsNoetherian B.toScheme := ⟨⟩
  let t := B.ι ≫ s
  have : Smooth t := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq B.ι s]
    exact top_unique fun y _ ↦ sub y.property
  obtain ⟨d,baseDim⟩ := exists_smoothOfRelativeDimension_of_connectedSpace t
  let g := f ∣_ B
  let V := f ⁻¹ᵁ B
  let M := (I V.ι).obj F
  have : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace V.toScheme := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian V.toScheme := ⟨⟩
  have dim := (dimension_over_open f g V.ι B.ι (morphismRestrict_ι f B)).trans bound
  have lM := pull V.ι F loc
  have small : HasGenericOrdinaryImages Λ (𝟙 B.toScheme) g M := by
    apply hasGenericOrdinaryImages_of_sourceComponents Λ (𝟙 _) g M
    intro O _ closed
    let p := O.ι ≫ g
    have : IsClosedImmersion O.ι := O.isClosedImmersion_ι_iff.mpr closed
    have : IsIntegral O.toScheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (p ≫ t)
    have lp := pull O.ι M lM
    obtain ⟨r,le,rel⟩ := exists_pureSmoothDimension_le_of_genericFiber p ((dimension_preimage_le O.ι g _).trans dim)
    rcases Nat.eq_zero_or_pos r with rfl | pos
    · have : Etale p := (Etale.iff_smoothOfRelativeDimension_zero _).mpr rel
      exact genericOrdinaryImages_of_quasiFinite Λ p _ (con _ lp)
    · exact test r d pos le t p _ lp
  obtain ⟨W,ne,rows⟩ := small
  refine ⟨B.ι ''ᵁ W,ne.image B.ι,fun q ↦ ?_⟩
  exact chart_image Λ B W _ ((IsConstructibleEtaleModule Λ).prop_of_iso ((I W.ι).mapIso
    (openBaseChange_higherDirectImage Λ f B.ι V.ι g (isPullback_morphismRestrict f B).flip F q)).symm (rows q))

/-- Over a perfect field it suffices to test integral varieties of fixed
positive relative dimension with the same kind of lisse coefficients. -/
theorem smoothLisseOrdinaryImages_of_pureTests [PerfectField k] {n : ℕ}
    (test : PureSmoothLisseOrdinaryImagesThrough k Λ n) : SmoothLisseOrdinaryImagesThrough k Λ n := by
  intro X S _ _ s _ _ f _ _ _ F loc bound
  exact genericOrdinaryImages_of_purePieces k Λ _ (fun a ↦ isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom a Λ)
    (fun _ ↦ isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant Λ) test s f F loc bound

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The rank-one constant sheaf on integral varieties of fixed positive
relative dimension is the only coefficient tested here. -/
@[expose] def PureSmoothConstantImagesThrough (n : ℕ) : Prop :=
  ∀ {X S : Scheme.{0}} [IsIntegral X] [IsIntegral S] [IsAffine S]
    (r d : ℕ), 0 < r → r ≤ n → ∀ (s : S ⟶ Spec (.of k))
    [SmoothOfRelativeDimension d s] [QuasiCompact s] (f : X ⟶ S)
    [SmoothOfRelativeDimension r f] [SmoothOfRelativeDimension (r + d) (f ≫ s)]
    [IsSeparated f] [QuasiCompact f], HasGenericOrdinaryImages (ZMod ℓ) (𝟙 S) f (unitSheaf (X := X) ℓ)

/-- For prime-field coefficients the connected constant test follows from
its fixed positive-dimensional cases over a smooth integral parameter base. -/
theorem smoothConnectedConstantImagesThrough_of_pure [PerfectField k] {n : ℕ}
    (test : PureSmoothConstantImagesThrough k ℓ n) : SmoothConnectedConstantImagesThrough k ℓ n := by
  let P (T : Scheme.{0}) (L : EtaleModules.{0,0} (ZMod ℓ) T) := Nonempty (L ≅ unitSheaf (X := T) ℓ)
  intro X S _ _ _ s _ _ f _ _ _ bound
  apply genericOrdinaryImages_of_purePieces k (ZMod ℓ) P (n := n) _ _ _ s f _ ⟨Iso.refl _⟩ bound
  · rintro T U a L ⟨e⟩
    exact ⟨(etaleModuleInverseImage.{0,0} (ZMod ℓ) a).mapIso e ≪≫
      (etaleModuleInverseImageConstantIso.{0,0} (ZMod ℓ) a).app (ModuleCat.of (ZMod ℓ) (ULift.{1} (ZMod ℓ)))⟩
  · rintro T L ⟨e⟩
    apply (IsConstructibleEtaleModule (ZMod ℓ)).prop_of_iso e.symm
    apply isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant
    exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ _
      (by rw [ModuleCat.isFG_iff]; exact Module.Finite.of_finite)
  · intro T B _ _ _ r d pos le t _ _ p _ _ _ _ G h
    obtain ⟨e⟩ := h
    obtain ⟨W,ne,rows⟩ := test r d pos le t p
    refine ⟨W,ne,fun q ↦ (IsConstructibleEtaleModule (ZMod ℓ)).prop_of_iso
      ((etaleModuleInverseImage.{0,0} (ZMod ℓ) W.ι).mapIso
        (((etaleModuleDirectImage.{0,0} (ZMod ℓ) p).rightDerived q).mapIso e.symm)) (rows q)⟩

end DimensionGrowth.Fourier
