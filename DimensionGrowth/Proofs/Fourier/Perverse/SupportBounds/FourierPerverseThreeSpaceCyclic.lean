/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseLissePurity
import StacksFrontier.AlgebraicGeometry.Flatness.FiniteOverSmooth
import StacksFrontier.AlgebraicGeometry.Curves.NodeEtaleLocal
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.SpecializationTrdeg
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! Actual three-space perverse truncation and derived direct-image
orthogonality at any nonzero invertible modulus on a geometric fibre. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [NeZero ℓ] (hi : IsUnit (ℓ : k))
local notation "Λ" => ZMod ℓ
local notation "V" => Spec (.of (MvPolynomial (Fin 3) k))
local notation "P" => vectorBoundedConstructible k 3 (Λ)
local notation "U" => vectorUpperCondition k 3 (Λ) 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (Λ) (V)) i
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f

include hi in
/-- The actual Ext² obstacle on a dense open vanishes for its whole
perverse upper half and any finite locally constant target. -/
theorem threeSpaceUpper_open_ext_two_vanish (W : (V).Opens) (ne : (W : Set (V)).Nonempty)
    (X : (P).FullSubcategory) (up : (U) X)
    (L : EtaleModules.{0,0} (Λ) W.toScheme)
    (ls : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) W.toScheme.smallEtaleTopology L) :
    Subsingleton (Abelian.Ext.{1} ((I W.ι).obj ((H 0).obj X.obj)) L 2) := by
  have : Nonempty W.toScheme := ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsNormal (V) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  let p := fourierVectorBase k 3
  have : SmoothOfRelativeDimension 3 p := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 3).mpr
        (Stacks.Flatness.isStandardSmoothOfRelativeDimension_mvPolynomial k 3))
  have : SmoothOfRelativeDimension 3 (W.ι ≫ p) := inferInstanceAs (SmoothOfRelativeDimension (0+3) (W.ι ≫ p))
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let M := (H 0).obj X.obj
  let e := ((I W.ι).mapDerivedCategoryHomologyIso 0).app (DerivedCategory.Plus.ι.obj X.obj)
  have pun : IsPunctualEtaleModule (Λ) ((I W.ι).obj M) :=
    (vectorUpper_denseOpen_punctual (Λ) k 3 W ne X up 0 (by decide)).of_epi e.hom
  apply closedStalks_ext_two_lisse_vanish k ℓ hi (W.ι ≫ p) 3 (by decide) _
    (isConstructibleEtaleModule_etaleModuleInverseImage (Λ) W.ι M (X.property.2 0)) pun _ L ls
  rintro _ ⟨s,rfl,nz⟩
  apply Stacks.Curves.isClosed_singleton_of_quasiFinite_preimage W.ι
  apply closure_subset_iff_isClosed.mp
  intro y hy
  by_contra neq
  have xne : W.ι (s.hom default) ≠ y := Ne.symm neq
  have lt := trdeg_residueField_lt_of_specialization k (V) p (specializes_iff_mem_closure.mpr hy) xne
  apply nz
  apply (isZero_perverseStalk_pullback_iff (Λ) W.ι s M).mpr
  apply up 0 (s.map W.ι) 1 _ (by decide)
  exact Cardinal.one_le_iff_ne_zero.mpr (ne_of_gt (zero_le.trans_lt lt))

include hi in
/-- A genuine three-degree finite lisse complex has right-orthogonal Rj_*.
The lisse sheaves and their extensions are defined only on the open. -/
theorem threeSpaceUpper_to_lisseDerivedDirectImage_zero (W : (V).Opens) (ne : (W : Set (V)).Nonempty)
    (N : DerivedCategory.Plus (EtaleModules.{0,0} (Λ) W.toScheme)) (geN : N.IsGE (-2)) (leN : N.IsLE 0)
    (ls : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ)
      W.toScheme.smallEtaleTopology ((DerivedCategory.Plus.homologyFunctor _ i).obj N))
    (X : (P).FullSubcategory) (up : (U) X)
    (f : X.obj ⟶ (etaleModuleDirectImage.{0,0} (Λ) W.ι).rightDerivedFunctorPlus.obj N) : f=0 := by
  have : Nonempty W.toScheme := ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsNormal (V) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  let adj := (etaleModuleInverseImageAdj.{0,0} (Λ) W.ι).rightDerivedFunctorPlus.ofNatIsoLeft
    (I W.ι).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
  let X' := (etaleModuleDerivedInverseImagePlus.{0,0} (Λ) W.ι).obj X.obj
  let e (i : ℤ) := ((I W.ι).mapDerivedCategoryHomologyIso i).app (DerivedCategory.Plus.ι.obj X.obj)
  have leX : X'.IsLE 0 := (DerivedCategory.Plus.isLE_iff X' 0).mpr (fun i h ↦
    ((I W.ι).map_isZero ((DerivedCategory.Plus.isLE_iff X.obj 0).mp
      (vectorUpperCondition_isLE k 3 (Λ) X 0 up) i h)).of_iso (e i))
  apply (adj.homEquiv X.obj N).symm.injective
  have z := threeDegrees_to_lisseThreeDegrees_zero (Λ) X' N leX
    (fun i h _ ↦ vectorUpper_denseOpen_punctual (Λ) k 3 W ne X up i (by omega)) geN leN ls
    (Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source (e 0).symm 2
      (threeSpaceUpper_open_ext_two_vanish k ℓ hi W ne X up _ (ls _ (by decide) (by decide))))
  exact (z _).trans (z _).symm

include hi in
/-- For a three-degree constructible complex, the ordinary R¹j_*
of the bottom local system is the only remaining finiteness input. -/
theorem threeSpacePerverseTruncation_of_denseFirstDirectImage (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-2)) (le : K.obj.IsLE 0) (W : (V).Opens) (ne : (W : Set (V)).Nonempty)
    (ls : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ)
      W.toScheme.smallEtaleTopology ((I W.ι).obj ((H i).obj K.obj)))
    (hc₁ : IsConstructibleEtaleModule (Λ) (((etaleModuleDirectImage.{0,0} (Λ) W.ι).rightDerived 1).obj
      ((I W.ι).obj ((H (-2:ℤ)).obj K.obj)))) : (U).extensionProduct (U).rightOrthogonal K :=
  threeSpacePerverseTruncation_of_denseExtTwo k (Λ) K ge le W ne ls (fun X up ↦
    threeSpaceUpper_open_ext_two_vanish k ℓ hi W ne X up _ (ls _ (by decide) (by decide))) hc₁

include hi in
/-- Constructibility of R¹j_* of finite local systems on nonempty opens of
three-space suffices for all bounded constructible truncation triangles. -/
theorem hasThreeSpacePerverseTruncations_of_firstDirectImage
    (fin : ∀ (W : (V).Opens), (W : Set (V)).Nonempty →
      ∀ M : EtaleModules.{0,0} (Λ) W.toScheme,
        Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) W.toScheme.smallEtaleTopology M →
          IsConstructibleEtaleModule (Λ) (((etaleModuleDirectImage.{0,0} (Λ) W.ι).rightDerived 1).obj M)) :
    HasVectorPerverseTruncations k 3 (Λ) := by
  apply hasVectorPerverseTruncations_of_window
  intro K ge le
  obtain ⟨A,na,a,b⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (Λ)
    (K.property.2 (-2)) (K.property.2 (-1))
  obtain ⟨B,nb,c,_⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (Λ)
    (K.property.2 0) (K.property.2 0)
  let W := A ⊓ B
  have ne : (W : Set (V)).Nonempty := nonempty_preirreducible_inter A.isOpen B.isOpen na nb
  have ra : Set.range W.ι.base ⊆ Set.range A.ι.base := by rw [W.range_ι,A.range_ι]; exact inf_le_left
  have rb : Set.range W.ι.base ⊆ Set.range B.ι.base := by rw [W.range_ι,B.range_ι]; exact inf_le_right
  have ls : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ)
      W.toScheme.smallEtaleTopology ((I W.ι).obj ((H i).obj K.obj)) := by
    intro i lo high
    rcases (show i=(-2) ∨ i=(-1) ∨ i=0 by omega) with rfl|rfl|rfl
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (Λ) _ a _ ra
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (Λ) _ b _ ra
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (Λ) _ c _ rb
  exact threeSpacePerverseTruncation_of_denseFirstDirectImage k ℓ hi K ge le W ne ls
    (fin W ne _ (ls _ (by decide) (by decide)))

end DimensionGrowth.Fourier
