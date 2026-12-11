/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlaneComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! A derived generic comparison can have nonconstructible higher
direct images. Only its first ordinary cohomology sheaf is needed. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin 2) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k 2 Λ
local notation "U" => vectorUpperCondition k 2 Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)

/-- For any ambient comparison in ordinary degrees ≥−1, only its H⁻¹
has to be constructible. The cone of the truncated fibre recovers a
bounded constructible comparison with the same generic injectivity. -/
theorem planePerverseTruncation_of_ambientGenericInjection (K : (P).FullSubcategory)
    (Y : DerivedCategory.Plus (A₀)) (f : K.obj ⟶ Y) (ge : Y.IsGE (-1))
    (hc : IsConstructibleEtaleModule Λ ((H (-1:ℤ)).obj Y))
    (right : ∀ X : (P).FullSubcategory, (U) X → ∀ h : X.obj ⟶ Y, h=0)
    (inj : ∀ s : GeometricPoint (V), s.hom default = genericPoint (V) →
      Mono ((G s).map ((H (-1:ℤ)).map f))) : (U).extensionProduct (U).rightOrthogonal K := by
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
        exact hc
      · exact C.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isGE Y (-1) (n-1) (by omega))
    · exact K.property.2 n
  have cL₀ : (P) L₀ := by
    obtain ⟨q,hq⟩ := K.property.1.1
    refine ⟨⟨⟨min q (-1),fun n hn ↦ ?_⟩,⟨0,(DerivedCategory.Plus.isLE_iff L₀ 0).mp hl⟩⟩,fun n ↦ ?_⟩
    · have iso := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 1 n (by omega) L
      apply IsZero.of_iso _ (asIso ((H n).map ((t.truncLTι 1).app L)))
      exact (DerivedCategory.HomologySequence.exact₁ E d (n-1) n (by omega)).isZero_X₂
        ((DerivedCategory.Plus.isZero_homology_of_isGE Y (-1) (n-1) (by omega)).eq_zero_of_src _) ((hq n (by omega)).eq_zero_of_tgt _)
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
  have hR : R.obj.IsGE (-1) := t.isGE₂ o.triangle o.mem (-1)
    (t.isGE_of_ge _ (-1) 1 (by decide)) ge
  refine planePerverseTruncation_of_genericInjection k Λ p ?_ hR ?_
  · intro X a up
    let u := (P).ι.map a
    have z : u ≫ o.m₃ = 0 := right X up _
    obtain ⟨v,hv⟩ := Triangle.coyoneda_exact₂ o.triangle o.mem u z
    have v₀ : v=0 := by
      have : t.IsLE ((P).ι.obj X) 0 := vectorUpperCondition_isLE k 2 Λ X 0 up
      have : t.IsGE ((t.truncGE 1).obj L) 1 := inferInstance
      exact t.zero v 0 1 (by decide)
    apply (P).ι.map_injective
    rw [Functor.map_zero]
    change u=0
    rw [hv,v₀,zero_comp]
  · intro s hs
    let D' := (H (-1:ℤ)) ⋙ (G s)
    let a := (P).ι.map p
    have eq : a ≫ o.m₃ = f := o.comm₃
    have : Mono (D'.map a ≫ D'.map o.m₃) := by
      rw [←Functor.map_comp,eq]
      exact inj s hs
    exact mono_of_mono (D'.map a) (D'.map o.m₃)

end DimensionGrowth.Fourier
