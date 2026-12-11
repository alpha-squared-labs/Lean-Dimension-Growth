/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerversePlaneTruncation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.PunctualLisseExtVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Nonzero generic local systems in ordinary degree −1 on affine spaces
of dimension at least two. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated
  Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "S" i:arg => DerivedCategory.Plus.singleFunctor (A₀) i

/-- The high ordinary cohomology of an upper-perverse object vanishes on
a dense open once its degree plus the ambient dimension is positive. -/
theorem vectorUpperCondition_punctual (X : (P).FullSubcategory) (hX : (U) X)
    (i : ℤ) (hi : 0 < i + m) : IsPunctualEtaleModule Λ ((H i).obj X.obj) := by
  apply (punctual_iff_genericStalks Λ _ (X.property.2 i)).mpr
  intro s hs
  exact hX i s m ((vector_fullResidueTrdeg_iff k m _).mpr hs) hi

/-- A locally constant sheaf placed in degree −1 admits no maps from the
perverse upper half in dimension at least two. This includes local systems
with arbitrary finite monodromy. -/
theorem vectorLisseMinusOne_hom_eq_zero (hm : 2 ≤ m) (M : A₀)
    (Q : ModuleCat.{1} Λ → Prop) (loc : Stacks.ConstantSheaf.IsLocallyConstantWith Λ
      (V).smallEtaleTopology Q M) (K : (P).FullSubcategory) (upper : (U) K)
    (f : K.obj ⟶ (S (-1:ℤ)).obj M) : f=0 := by
  have : IsNormal (V) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  let t := DerivedCategory.Plus.TStructure.t (C := (A₀))
  let L := (t.truncLT 0).obj K.obj
  let R := (t.truncGE 0).obj K.obj
  let D := (t.triangleLTGE 0).obj K.obj
  have dist := t.triangleLTGE_distinguished 0 K.obj
  have : K.obj.IsLE 0 := vectorUpperCondition_isLE k m Λ K 0 upper
  have pNeg := vectorUpperCondition_punctual k m Λ K upper (-1) (by omega)
  have p₀ := vectorUpperCondition_punctual k m Λ K upper 0 (by omega)
  have l : L.IsLE (-1) := t.isLE_truncLT_obj K.obj 0 (-1) (by decide)
  have hι := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 0 (-1) (by decide) K.obj
  have pL : IsPunctualEtaleModule Λ ((H (-1:ℤ)).obj L) :=
    pNeg.of_mono ((H (-1:ℤ)).map ((t.truncLTι 0).app K.obj))
  have zL : D.mor₁ ≫ f = 0 := by
    have : D.obj₁.IsLE (-1) := l
    apply DerivedCategory.Plus.ι.map_injective
    rw [Functor.map_zero]
    apply DerivedCategory.eq_zero_of_isLE_of_isGE_of_homologyFunctor_map_eq_zero (-1)
    change (H (-1:ℤ)).map (D.mor₁ ≫ f)=0
    let e := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) (-1)).app M
    apply (cancel_mono e.hom).mp
    rw [zero_comp]
    exact pL.eq_zero_of_isLocallyConstantWith Q loc _
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ D dist f zL
  have geR : R.IsGE 0 := inferInstanceAs (t.IsGE ((t.truncGE 0).obj K.obj) 0)
  have leR : R.IsLE 0 := inferInstanceAs (t.IsLE ((t.truncGE 0).obj K.obj) 0)
  obtain ⟨N,⟨e⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE R 0
  have hπ := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app 0 0 (by decide) K.obj
  let cmp := asIso ((H 0).map ((t.truncGEπ 0).app K.obj)) ≪≫ (H 0).mapIso e ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) 0).app N
  have pN : IsPunctualEtaleModule Λ N := p₀.of_epi cmp.hom
  have zR : g = 0 := by
    apply (cancel_epi e.inv).mp
    rw [comp_zero]
    exact singleFunctor_hom_eq_zero_of_isPunctual_of_isLocallyConstantWith Λ pN Q loc 0 (-1) (by decide) _
  rw [hg,zR,comp_zero]

local notation "W" => {s : GeometricPoint (V) | 1 ≤ residueTrdeg k (fourierVectorBase k m) (s.hom default)}

omit [Finite Λ] in
private theorem vectorZero_hom_eq_zero (M : A₀)
    (free : ∀ T : A₀, IsConstructibleEtaleModule Λ T → stalksZeroOn Λ (W) T → ∀ a : T ⟶ M, a = 0)
    (K : (P).FullSubcategory) (upper : (U) K) (f : K.obj ⟶ (S 0).obj M) : f = 0 := by
  have : K.obj.IsLE 0 := vectorUpperCondition_isLE k m Λ K 0 upper
  have pt : stalksZeroOn Λ (W) ((H 0).obj K.obj) := fun s hs ↦ upper 0 s 1 (by simpa using hs) (by decide)
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_zero]
  apply DerivedCategory.eq_zero_of_isLE_of_isGE_of_homologyFunctor_map_eq_zero 0
  change (H 0).map f=0
  let e := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) 0).app M
  apply (cancel_mono e.hom).mp
  rw [zero_comp]
  exact free _ (K.property.2 0) pt _

/-- The whole two-degree complex is right orthogonal if H⁻¹ is locally
constant and H⁰ has no zero-dimensional subobjects. No splitting of its
ordinary truncation triangle is imposed. -/
theorem vectorLisseWindow_rightOrthogonal (hm : 2 ≤ m) (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-1)) (le : K.obj.IsLE 0) (Q : ModuleCat.{1} Λ → Prop)
    (loc : Stacks.ConstantSheaf.IsLocallyConstantWith Λ (V).smallEtaleTopology Q
      ((H (-1:ℤ)).obj K.obj))
    (free : ∀ T : A₀, IsConstructibleEtaleModule Λ T → stalksZeroOn Λ (W) T → ∀ a : T ⟶ (H 0).obj K.obj, a=0) :
    (U).rightOrthogonal K := by
  intro X f hX
  have : K.obj.IsLE (-1+1) := by simpa using le
  obtain ⟨M,N,i,p,b,dist,⟨eM⟩,⟨eN⟩⟩ :=
    Stacks.DerivedCategoryPlus.exists_distTriang_singleFunctor_of_isGE_of_isLE K.obj (-1)
  let D := Triangle.mk i p b
  let g := (P).ι.map f
  have zp : g ≫ p = 0 := by
    let e := (S 0).mapIso eN
    apply (cancel_mono e.hom).mp
    rw [zero_comp]
    exact vectorZero_hom_eq_zero k m Λ _ free X hX _
  obtain ⟨l,hl⟩ := Triangle.coyoneda_exact₂ D dist g zp
  have zl : l=0 := by
    apply (cancel_mono ((S (-1:ℤ)).mapIso eM).hom).mp
    rw [zero_comp]
    exact vectorLisseMinusOne_hom_eq_zero k m Λ hm _ Q loc X hX _
  apply (P).ι.map_injective
  rw [Functor.map_zero]
  change g = 0
  rw [hl,zl,zero_comp]

/-- In this generic nonvanishing branch, the perverse truncation triangle
has zero upper part and the given two-degree complex as its lower part. -/
theorem vectorPerverseTruncation_of_lisseWindow (hm : 2 ≤ m) (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-1)) (le : K.obj.IsLE 0) (Q : ModuleCat.{1} Λ → Prop)
    (loc : Stacks.ConstantSheaf.IsLocallyConstantWith Λ (V).smallEtaleTopology Q ((H (-1:ℤ)).obj K.obj))
    (free : ∀ T : A₀, IsConstructibleEtaleModule Λ T → stalksZeroOn Λ (W) T → ∀ a : T ⟶ (H 0).obj K.obj, a=0) :
    (U).extensionProduct (U).rightOrthogonal K := by
  have : (U).ContainsZero := ⟨_,isZero_zero _,fun i s n hn gt ↦
    (smallEtaleStalkAb s.hom).map_isZero ((etaleModuleForgetAb.{0,0} Λ (V)).map_isZero
      ((H i).map_isZero ((P).ι.map_isZero (isZero_zero _))))⟩
  exact ObjectProperty.le_extensionProduct_right (U) K
    (vectorLisseWindow_rightOrthogonal k m Λ hm K ge le Q loc free)

/-- On the affine plane and in higher dimensions a two-degree local
system belongs to the lower orthogonal even when its extension is non-split. -/
theorem vectorLocallyConstantWindow_rightOrthogonal (hm : 2 ≤ m) (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-1)) (le : K.obj.IsLE 0) (Q R : ModuleCat.{1} Λ → Prop)
    (neg : Stacks.ConstantSheaf.IsLocallyConstantWith Λ (V).smallEtaleTopology Q ((H (-1:ℤ)).obj K.obj))
    (top : Stacks.ConstantSheaf.IsLocallyConstantWith Λ (V).smallEtaleTopology R ((H 0).obj K.obj)) :
    (U).rightOrthogonal K := by
  have : IsNormal (V) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  apply vectorLisseWindow_rightOrthogonal k m Λ hm K ge le Q neg
  intro T hc support a
  have pt : IsPunctualEtaleModule Λ T := (punctual_iff_genericStalks Λ _ hc).mpr (by
    intro s hs
    have pos : (1 : Cardinal) ≤ (m : Cardinal) := by exact_mod_cast (show 1 ≤ m by omega)
    exact support s (pos.trans ((vector_fullResidueTrdeg_iff k m _).mpr hs)))
  exact pt.eq_zero_of_isLocallyConstantWith R top a

end DimensionGrowth.Fourier
