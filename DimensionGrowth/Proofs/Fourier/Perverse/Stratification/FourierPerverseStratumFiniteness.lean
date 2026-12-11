/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseWindowInduction
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseStratumWindow
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseWindowDirectImage
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseSmoothPointStratum
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.WeakSerre.FiniteTypeLocallyConstant

/-! In all dimensions, construct the perverse truncation triangles from the
ordinary positive higher direct images of finite lisse sheaves on smooth strata. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize hasSheafify_over_etaleModules_locallyConstantSections
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [PerfectField k] (m N : ℕ) [NeZero N]
variable (A : Type) [CommRing A] [Finite A]
local notation "Λ" => A
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "π" => fourierVectorBase k m
local notation "P" => vectorBoundedConstructible k m (Λ)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (Λ) (V)) i
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "G" s:arg => etaleModuleForgetAb.{0,0} (Λ) (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)

/-- Only the degrees from one to e−2 of the ordinary higher direct image
are used on a smooth integral e-dimensional stratum. -/
@[expose] def SmoothStratumHigherDirectImagesOver : Prop :=
  ∀ {W : Scheme.{0}} [IsNoetherian W] [IsIntegral W] (j : W ⟶ (V)) [IsImmersion j]
    (e : ℕ) [SmoothOfRelativeDimension e (j ≫ (π))] (L : EtaleModules.{0,0} (Λ) W),
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) W.smallEtaleTopology L →
    ∀ q : ℕ, 0 < q → q+2 ≤ e → IsConstructibleEtaleModule (Λ) (((D j).rightDerived q).obj L)

/-- The cyclic coefficient case of the smooth-stratum finiteness test. -/
abbrev SmoothStratumHigherDirectImages := SmoothStratumHigherDirectImagesOver k m (ZMod N)

/-- A smooth chart through x gives the actual comparison K → Rj_*j^*K.
Its bottom map is injective at every geometric point over x. -/
theorem vectorWindowPointComparisons_of_smoothDirectImages_flat (φ : ZMod N →+* A) (flat : φ.Flat) (hi : IsUnit (N : k))
    (finite : SmoothStratumHigherDirectImagesOver k m A) (d : ℕ) :
    HasVectorWindowPointComparisons k m (Λ) d := by
  classical
  intro K ge le x large
  let family (i : ↥(Finset.Icc (-(d:ℤ)) 0)) := (H i.val).obj K.obj
  obtain ⟨W,intW,noethW,j,imm,e,sm,hx,ed,loc⟩ :=
    vectorPoint_smoothStratum k m (Λ) x family (fun i ↦ K.property.2 i.val)
  have de : d+1 ≤ e := by exact_mod_cast large.trans ed
  have : Smooth (j ≫ (π)) := SmoothOfRelativeDimension.smooth e _
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W := isNormal_of_smooth (j ≫ (π))
  let J := (I j)
  let RI := etaleModuleDerivedInverseImagePlus.{0,0} (Λ) j
  let M := RI.obj K.obj
  let F := D j
  let Y := F.rightDerivedFunctorPlus.obj M
  let adj := (etaleModuleInverseImageAdj.{0,0} (Λ) j).rightDerivedFunctorPlus.ofNatIsoLeft
    J.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
  let u := adj.unit.app K.obj
  let cmp (b : ℤ) := (J.mapDerivedCategoryHomologyIso b).app (DerivedCategory.Plus.ι.obj K.obj)
  have geM : M.IsGE (-(d:ℤ)) := (DerivedCategory.Plus.isGE_iff _ _).mpr fun b hb ↦
    (J.map_isZero ((DerivedCategory.Plus.isGE_iff _ _).mp ge b hb)).of_iso (cmp b)
  have leM : M.IsLE 0 := (DerivedCategory.Plus.isLE_iff _ _).mpr fun b hb ↦
    (J.map_isZero ((DerivedCategory.Plus.isLE_iff _ _).mp le b hb)).of_iso (cmp b)
  have ls (b : ℤ) (hb : b ≤ 0) : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ)
      W.smallEtaleTopology ((DerivedCategory.Plus.homologyFunctor _ b).obj M) := by
    by_cases low : -(d:ℤ) ≤ b
    · exact isLocallyConstantWith_of_iso.{0} (Λ) _ (cmp b).symm (loc ⟨b,Finset.mem_Icc.mpr ⟨low,hb⟩⟩)
    · exact isLocallyConstantWith_of_iso.{0} (Λ) _
        ((DerivedCategory.Plus.isGE_iff _ _).mp geM b (lt_of_not_ge low)).isoZero.symm
        (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_zero _ _)
  refine ⟨Y,u,F.isGE_rightDerivedFunctorPlus_obj M _,?_,?_,?_⟩
  · intro i ni lt
    apply window_directImage_cohomology_constructible (Λ) j (-(d:ℤ)) 0 i M geM leM
    intro b db b0 q eq
    by_cases hq : q = 0
    · subst q
      exact (IsConstructibleEtaleModule (Λ)).prop_of_iso (F.rightDerivedZeroIsoSelf.app _).symm
        (vectorStratum_lisseDirectImage_constructible k m (Λ) j _ (ls b b0))
    · exact finite j e _ (ls b b0) q (by omega) (by omega)
  · exact vectorUpper_smoothStratum_lisseWindow_directImage_zero_flat k m N hi φ flat j j.isEmbedding e M
      ((DerivedCategory.Plus.TStructure.t (C := EtaleModules.{0,0} (Λ) W)).isGE_of_ge M _ (-(d:ℤ)) (by omega))
      leM (fun b _ b0 ↦ ls b b0)
  · intro s hs
    let b : ℤ := -(d:ℤ)
    let a := (H b).map u
    have : IsSplitMono (RI.map u) := IsSplitMono.mk' ⟨adj.counit.app M,adj.left_triangle_components K.obj⟩
    let H' := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (Λ) W) b
    let θ := J.mapDerivedCategoryHomologyIso b
    let eY := θ.app (DerivedCategory.Plus.ι.obj Y)
    have square : H'.map (RI.map u) ≫ eY.hom = (cmp b).hom ≫ J.map a :=
      θ.hom.naturality (DerivedCategory.Plus.ι.map u)
    have : Mono ((cmp b).hom ≫ J.map a) := square ▸
      (inferInstanceAs (Mono (H'.map (RI.map u) ≫ eY.hom)))
    have : Mono (J.map a) := (cmp b).inv_hom_id_assoc (J.map a) ▸
      (inferInstanceAs (Mono ((cmp b).inv ≫ (cmp b).hom ≫ J.map a)))
    let t := GeometricPoint.ofPoint W (genericPoint W)
    have z := (isZero_kernel_of_mono (J.map a)).of_iso (PreservesKernel.iso J a)
    have z' := (isZero_perverseStalk_pullback_iff (Λ) j t (kernel a)).mp
      ((smallEtaleStalkAb t.hom).map_isZero ((etaleModuleForgetAb.{0,0} (Λ) W).map_isZero z))
    have same : s.hom default = (t.map j).hom default := by
      rw [hs]
      change x = j (t.hom default)
      rw [GeometricPoint.ofPoint_liesOver,hx]
    let T := (G s)
    have zS : IsZero (T.obj (kernel a)) := isZero_stalkAb_of_samePoint s (t.map j) same
      ((etaleModuleForgetAb.{0,0} (Λ) (V)).obj (kernel a)) z'
    exact (Preadditive.mono_iff_isZero_kernel (T.map a)).mpr (zS.of_iso (PreservesKernel.iso T a).symm)

/-- Flat coefficient extension preserves the construction of the point comparisons from
ordinary direct-image finiteness over the extended ring. -/
theorem hasVectorPerverseTruncations_of_smoothDirectImages_flat (φ : ZMod N →+* A)
    (flat : φ.Flat) (hi : IsUnit (N : k)) (finite : SmoothStratumHigherDirectImagesOver k m A) :
    HasVectorPerverseTruncations k m A :=
  hasVectorPerverseTruncations_of_pointComparisons k m A
    (fun d _ _ ↦ vectorWindowPointComparisons_of_smoothDirectImages_flat k m N A φ flat hi finite d)

/-- The smooth-stratum comparison for cyclic coefficients. -/
theorem vectorWindowPointComparisons_of_smoothDirectImages (hi : IsUnit (N : k))
    (finite : SmoothStratumHigherDirectImages k m N) (d : ℕ) :
    HasVectorWindowPointComparisons k m (ZMod N) d :=
  vectorWindowPointComparisons_of_smoothDirectImages_flat k m N (ZMod N) (RingHom.id _)
    (RingHom.Flat.id _) hi finite d

/-- In arbitrary dimension over a perfect field, the indicated
ordinary finiteness on smooth locally closed strata supplies a distinguished
middle-perverse truncation triangle inside the original constructible category. -/
theorem hasVectorPerverseTruncations_of_smoothDirectImages (hi : IsUnit (N : k))
    (finite : SmoothStratumHigherDirectImages k m N) : HasVectorPerverseTruncations k m (ZMod N) :=
  hasVectorPerverseTruncations_of_pointComparisons k m (ZMod N)
    (fun d _ _ ↦ vectorWindowPointComparisons_of_smoothDirectImages k m N hi finite d)

end DimensionGrowth.Fourier
