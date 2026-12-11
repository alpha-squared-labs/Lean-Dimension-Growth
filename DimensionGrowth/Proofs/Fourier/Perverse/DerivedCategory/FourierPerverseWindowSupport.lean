/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! The support of the bottom cohomology after removing the derived comparison at a point. -/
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
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)


local notation "bottomSupport" l:arg K:arg => smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ (V)).obj ((H l).obj (ObjectProperty.FullSubcategory.obj K)))

/-- Removing a comparison at a single point produces a bounded
constructible fibre in degrees [l,0], a right-orthogonal quotient, and a
smaller bottom support omitting the prescribed point. -/
theorem vectorWindow_removePointInDegree (l : ℤ) (hl₀ : l ≤ 0) (K : (P).FullSubcategory)
    (geK : K.obj.IsGE l) (x : (V))
    (Y : DerivedCategory.Plus (A₀)) (f : K.obj ⟶ Y) (ge : Y.IsGE l)
    (hc : ∀ n : ℤ, l ≤ n → n < 0 → IsConstructibleEtaleModule Λ ((H n).obj Y))
    (right : ∀ X : (P).FullSubcategory, (U) X → ∀ h : X.obj ⟶ Y, h=0)
    (inj : ∀ s : GeometricPoint (V), s.hom default = x →
      Mono ((G s).map ((H l).map f))) :
    ∃ (K₀ R : (P).FullSubcategory) (i : K₀ ⟶ K) (p : K ⟶ R) (b : R ⟶ K₀⟦(1:ℤ)⟧),
      Triangle.mk i p b ∈ distTriang _ ∧ K₀.obj.IsGE l ∧ K₀.obj.IsLE 0 ∧
      (U).rightOrthogonal R ∧ (bottomSupport l K₀) ⊆ (bottomSupport l K) ∧ x ∉ (bottomSupport l K₀) := by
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
    · by_cases h : l ≤ n-1
      · exact hc (n-1) h (by omega)
      · exact C.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isGE Y l (n-1) (by omega))
    · exact K.property.2 n
  have cL₀ : (P) L₀ := by
    obtain ⟨q,hq⟩ := K.property.1.1
    refine ⟨⟨⟨min q l,fun n hn ↦ ?_⟩,⟨0,(DerivedCategory.Plus.isLE_iff L₀ 0).mp hl⟩⟩,fun n ↦ ?_⟩
    · have iso := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 1 n (by omega) L
      apply IsZero.of_iso _ (asIso ((H n).map ((t.truncLTι 1).app L)))
      exact (DerivedCategory.HomologySequence.exact₁ E d (n-1) n (by omega)).isZero_X₂
        ((DerivedCategory.Plus.isZero_homology_of_isGE Y l (n-1) (by omega)).eq_zero_of_src _) ((hq n (by omega)).eq_zero_of_tgt _)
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
  have hR : R.obj.IsGE l := t.isGE₂ o.triangle o.mem l
    (t.isGE_of_ge _ l 1 (by omega)) ge

  have ge₀ : L₀.IsGE l := by
    apply (DerivedCategory.Plus.isGE_iff _ _).mpr
    intro n hn
    have iso := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 1 n (by omega) L
    apply IsZero.of_iso _ (asIso ((H n).map ((t.truncLTι 1).app L)))
    exact (DerivedCategory.HomologySequence.exact₁ E d (n-1) n (by omega)).isZero_X₂
      ((DerivedCategory.Plus.isZero_homology_of_isGE Y l (n-1) (by omega)).eq_zero_of_src _)
      ((DerivedCategory.Plus.isZero_homology_of_isGE K.obj l n hn).eq_zero_of_tgt _)
  have mh : Mono ((H l).map i) := by
    change Mono ((DerivedCategory.homologyFunctor (A₀) l).map E.mor₁)
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff E d (l-1) l (by omega)]
    exact (DerivedCategory.Plus.isZero_homology_of_isGE Y l (l-1) (by omega)).eq_zero_of_src _
  have mono : Mono ((H l).map ((P).ι.map g)) := by
    change Mono ((H l).map ((t.truncLTι 1).app L ≫ i))
    rw [Functor.map_comp]
    have iso := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 1 l (by omega) L
    infer_instance
  refine ⟨K₀,R,g,p,c,dr,ge₀,hl,?_,?_,?_⟩
  · intro X a up
    let u := (P).ι.map a
    have z : u ≫ o.m₃ = 0 := right X up _
    obtain ⟨v,hv⟩ := Triangle.coyoneda_exact₂ o.triangle o.mem u z
    have v₀ : v=0 := by
      have : t.IsLE ((P).ι.obj X) 0 := vectorUpperCondition_isLE k m Λ X 0 up
      have : t.IsGE ((t.truncGE 1).obj L) 1 := inferInstance
      exact t.zero v 0 1 (by decide)
    apply (P).ι.map_injective
    rw [Functor.map_zero]
    change u=0
    rw [hv,v₀,zero_comp]

  · rintro _ ⟨s,hs,nz⟩
    refine ⟨s,hs,fun h ↦ nz (h.of_mono ((G s).map ((H l).map ((P).ι.map g))))⟩
  · rintro ⟨s,hs,nz⟩
    let F := (H l) ⋙ (G s)
    let a := (P).ι.map g
    have ma : Mono (F.map a) := inferInstanceAs (Mono ((G s).map ((H l).map ((P).ι.map g))))
    have mb : Mono (F.map f) := inj s hs
    have z : a ≫ f = 0 := by
      change ((t.truncLTι 1).app L ≫ i) ≫ f=0
      rw [Category.assoc, show i ≫ f=0 from comp_distTriang_mor_zero₁₂ D dist,comp_zero]
    apply nz
    apply (IsZero.iff_id_eq_zero (F.obj K₀.obj)).mpr
    rw [←cancel_mono (F.map a),←cancel_mono (F.map f),Category.assoc,
      ←Functor.map_comp,z,Functor.map_zero,comp_zero,zero_comp,zero_comp]

/-- Removing a comparison at a single point produces a bounded
constructible two-degree fibre, a right-orthogonal quotient, and a
smaller bottom support omitting the prescribed point. -/
theorem vectorWindow_removePoint (K : (P).FullSubcategory)
    (geK : K.obj.IsGE (-1)) (x : (V))
    (Y : DerivedCategory.Plus (A₀)) (f : K.obj ⟶ Y) (ge : Y.IsGE (-1))
    (hc : IsConstructibleEtaleModule Λ ((H (-1:ℤ)).obj Y))
    (right : ∀ X : (P).FullSubcategory, (U) X → ∀ h : X.obj ⟶ Y, h=0)
    (inj : ∀ s : GeometricPoint (V), s.hom default = x →
      Mono ((G s).map ((H (-1:ℤ)).map f))) :
    ∃ (K₀ R : (P).FullSubcategory) (i : K₀ ⟶ K) (p : K ⟶ R) (b : R ⟶ K₀⟦(1:ℤ)⟧),
      Triangle.mk i p b ∈ distTriang _ ∧ K₀.obj.IsGE (-1) ∧ K₀.obj.IsLE 0 ∧
      (U).rightOrthogonal R ∧ (bottomSupport (-1:ℤ) K₀) ⊆ (bottomSupport (-1:ℤ) K) ∧ x ∉ (bottomSupport (-1:ℤ) K₀) :=
  vectorWindow_removePointInDegree k m Λ (-1) (by decide) K geK x Y f ge (by
    intro n lo hi
    obtain rfl : n = -1 := by omega
    exact hc) right inj

end DimensionGrowth.Fourier
