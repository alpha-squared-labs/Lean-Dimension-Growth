/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseThreeSpaceWindow
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-! A comparison for the remaining geometric generic degree −2 on affine three-space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin 3) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k 3 Λ
local notation "U" => vectorUpperCondition k 3 Λ 0
local notation "O" => (U).rightOrthogonal
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)

/-- A map to a right-orthogonal complex in ordinary degrees ≥−2, injective
on geometric generic H⁻², gives the full perverse truncation of the source.
All other cohomology sheaves and the extension data of the source are unrestricted. -/
theorem threeSpacePerverseTruncation_of_genericMinusTwoInjection {K Y : (P).FullSubcategory}
    (f : K ⟶ Y) (right : (O) Y) (ge : Y.obj.IsGE (-2))
    (inj : ∀ s : GeometricPoint (V), s.hom default = genericPoint (V) →
      Mono ((G s).map ((H (-2:ℤ)).map ((P).ι.map f)))) :
    (U).extensionProduct (O) K := by
  obtain ⟨L,i,b,dist⟩ := distinguished_cocone_triangle₁ f
  let D := Triangle.mk i f b
  let E := (P).ι.mapTriangle.obj D
  let T := DerivedCategory.Plus.ι.mapTriangle.obj E
  have dist' := (P).ι.map_distinguished D dist
  have d := DerivedCategory.Plus.ι.map_distinguished E dist'
  have mono : Mono ((H (-2:ℤ)).map E.mor₁) := by
    change Mono ((DerivedCategory.homologyFunctor (A₀) (-2)).map T.mor₁)
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T d (-3) (-2) (by decide)]
    exact (DerivedCategory.Plus.isZero_homology_of_isGE Y.obj (-2) (-3) (by decide)).eq_zero_of_src _
  have left := threeSpacePerverseTruncation_of_genericMinusTwo k Λ L (by
    intro s hs
    have h := inj s hs
    let α := (G s).map ((H (-2:ℤ)).map E.mor₁)
    let β := (G s).map ((H (-2:ℤ)).map E.mor₂)
    have : Mono β := h
    have : Mono α := inferInstanceAs (Mono ((G s).map ((H (-2:ℤ)).map E.mor₁)))
    have z : α ≫ β = 0 := by
      simp only [α,β,←Functor.map_comp, comp_distTriang_mor_zero₁₂ E dist',Functor.map_zero]
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [←cancel_mono α,←cancel_mono β,Category.assoc, z, comp_zero, zero_comp, zero_comp])
  have h : ((U).extensionProduct (O)).extensionProduct (O) K := ⟨L,Y,i,f,b,dist,left,right⟩
  rw [ObjectProperty.extensionProduct_assoc] at h
  exact ObjectProperty.monotone_extensionProduct_right (U)
    (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) K h

/-- In three-space, a generic comparison may be merely bounded below.
Only its cohomology sheaves in degrees −2 and −1 have to be constructible
when its H⁻² detects the geometric generic stalk of the source. -/
theorem threeSpacePerverseTruncation_of_ambientMinusTwoInjection (K : (P).FullSubcategory)
    (Y : DerivedCategory.Plus (A₀)) (f : K.obj ⟶ Y) (ge : Y.IsGE (-2))
    (hc : IsConstructibleEtaleModule Λ ((H (-2:ℤ)).obj Y))
    (hc₁ : IsConstructibleEtaleModule Λ ((H (-1:ℤ)).obj Y))
    (right : ∀ X : (P).FullSubcategory, (U) X → ∀ h : X.obj ⟶ Y, h=0)
    (inj : ∀ s : GeometricPoint (V), s.hom default = genericPoint (V) →
      Mono ((G s).map ((H (-2:ℤ)).map f))) : (U).extensionProduct (U).rightOrthogonal K := by
  let C := IsConstructibleEtaleModule (X := (V)) Λ
  have : C.IsSerreClass := constructibleSerre Λ (V)
  let t := DerivedCategory.Plus.TStructure.t (C := (A₀))
  obtain ⟨L,i,b,dist⟩ := distinguished_cocone_triangle₁ f
  let D := Triangle.mk i f b
  let E := DerivedCategory.Plus.ι.mapTriangle.obj D
  have d := DerivedCategory.Plus.ι.map_distinguished D dist
  let L₀ := (t.truncLT 1).obj L
  have hl : L₀.IsLE 0 := t.isLE_truncLT_obj L 1 0 (by decide)
  have cL : ∀ n : ℤ, n ≤ 0 → C ((H n).obj L) := by
    intro n hn
    apply C.prop_X₂_of_exact (DerivedCategory.HomologySequence.exact₁ E d (n-1) n (by omega))
    · by_cases h : n=0
      · subst n
        exact hc₁
      · by_cases hn₁ : n = -1
        · subst n
          exact hc
        · exact C.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isGE Y (-2) (n-1) (by omega))
    · exact K.property.2 n
  have cL₀ : (P) L₀ := by
    obtain ⟨q,hq⟩ := K.property.1.1
    refine ⟨⟨⟨min q (-2),fun n hn ↦ ?_⟩,⟨0,(DerivedCategory.Plus.isLE_iff L₀ 0).mp hl⟩⟩,fun n ↦ ?_⟩
    · have iso := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 1 n (by omega) L
      apply IsZero.of_iso _ (asIso ((H n).map ((t.truncLTι 1).app L)))
      exact (DerivedCategory.HomologySequence.exact₁ E d (n-1) n (by omega)).isZero_X₂
        ((DerivedCategory.Plus.isZero_homology_of_isGE Y (-2) (n-1) (by omega)).eq_zero_of_src _) ((hq n (by omega)).eq_zero_of_tgt _)
    · by_cases hn : n≤0
      · have iso := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 1 n (by omega) L
        exact C.prop_of_iso (asIso ((H n).map ((t.truncLTι 1).app L))).symm (cL n hn)
      · exact C.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isLE L₀ 0 n (by omega))
  let K₀ : (P).FullSubcategory := ⟨L₀,cL₀⟩
  let g : K₀ ⟶ K := ObjectProperty.homMk ((t.truncLTι 1).app L ≫ i)
  obtain ⟨R,p,c,dr⟩ := distinguished_cocone_triangle g
  let T := Triangle.mk g p c
  have dr' := (P).ι.map_distinguished T dr
  let o := someOctahedron rfl (t.triangleLTGE_distinguished 1 L) dist dr'
  have : t.IsGE o.triangle.obj₁ 1 := inferInstanceAs (t.IsGE ((t.truncGE 1).obj L) 1)
  have hR : R.obj.IsGE (-2) := t.isGE₂ o.triangle o.mem (-2)
    (t.isGE_of_ge _ (-2) 1 (by decide)) ge
  refine threeSpacePerverseTruncation_of_genericMinusTwoInjection k Λ p ?_ hR ?_
  · intro X a up
    let u := (P).ι.map a
    have z : u ≫ o.m₃ = 0 := right X up _
    obtain ⟨v,hv⟩ := Triangle.coyoneda_exact₂ o.triangle o.mem u z
    have v₀ : v=0 := by
      have : t.IsLE ((P).ι.obj X) 0 := vectorUpperCondition_isLE k 3 Λ X 0 up
      have : t.IsGE ((t.truncGE 1).obj L) 1 := inferInstance
      exact t.zero v 0 1 (by decide)
    apply (P).ι.map_injective
    rw [Functor.map_zero]
    change u=0
    rw [hv,v₀,zero_comp]
  · intro s hs
    let D' := (H (-2:ℤ)) ⋙ (G s)
    let a := (P).ι.map p
    have eq : a ≫ o.m₃ = f := o.comm₃
    have : Mono (D'.map a ≫ D'.map o.m₃) := by
      rw [←Functor.map_comp,eq]
      exact inj s hs
    exact mono_of_mono (D'.map a) (D'.map o.m₃)

end DimensionGrowth.Fourier
