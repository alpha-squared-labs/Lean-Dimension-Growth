/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseLisseOrthogonal
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-! On the affine plane a comparison injective on generic H⁻¹ reduces the
remaining truncation to a complex with zero generic H⁻¹. -/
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
local notation "V" => Spec (.of (MvPolynomial (Fin 2) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k 2 Λ
local notation "U" => vectorUpperCondition k 2 Λ 0
local notation "O" => (U).rightOrthogonal
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)

/-- Only geometric generic H⁻¹ matters on the plane; positive ordinary
cohomology is absorbed into the right orthogonal as well. -/
theorem planePerverseTruncation_of_genericVanishing_allDegrees (K : (P).FullSubcategory)
    (van : ∀ s : GeometricPoint (V), s.hom default = genericPoint (V) →
      IsZero ((G s).obj ((H (-1:ℤ)).obj K.obj))) : (U).extensionProduct (O) K := by
  let t := (P).tStructure (DerivedCategory.Plus.TStructure.t (C := (A₀)))
  let D := (t.triangleLTGE 1).obj K
  let E := (P).ι.mapTriangle.obj D
  have dist := t.triangleLTGE_distinguished 1 K
  have dist' := (P).ι.map_distinguished D dist
  have ge : E.obj₃.IsGE 1 := ((P).tStructure_isGE_iff _ _ _).mp
    (inferInstanceAs (t.IsGE ((t.truncGE 1).obj K) 1))
  have le : E.obj₁.IsLE 0 := ((P).tStructure_isLE_iff _ _ _).mp (t.isLE_truncLT_obj K 1 0 (by decide))
  have iso := DerivedCategory.Plus.isIso_homologyMap_mor₁_of_isGE₃ E dist' (-1) 1 ge (by decide)
  have left := planePerverseTruncation_of_genericVanishing k Λ D.obj₁ le
    (fun s hs ↦ (van s hs).of_iso ((G s).mapIso (asIso ((H (-1:ℤ)).map E.mor₁))))
  have right : (O) D.obj₃ := by
    intro Z a hz
    have : t.IsLE Z 0 := ((P).tStructure_isLE_iff _ _ _).mpr (vectorUpperCondition_isLE k 2 Λ Z 0 hz)
    have : t.IsGE D.obj₃ 1 := ((P).tStructure_isGE_iff _ _ _).mpr ge
    exact t.zero a 0 1 (by decide)
  have h : ((U).extensionProduct (O)).extensionProduct (O) K :=
    ⟨D.obj₁,D.obj₃,D.mor₁,D.mor₂,D.mor₃,dist,left,right⟩
  rw [ObjectProperty.extensionProduct_assoc] at h
  exact ObjectProperty.monotone_extensionProduct_right (U)
    (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) K h

/-- A map to a right-orthogonal complex in ordinary degrees ≥−1, injective
on geometric generic H⁻¹, gives the full perverse truncation of the source.
All other cohomology sheaves and the extension data of the source are unrestricted. -/
theorem planePerverseTruncation_of_genericInjection {K Y : (P).FullSubcategory}
    (f : K ⟶ Y) (right : (O) Y) (ge : Y.obj.IsGE (-1))
    (inj : ∀ s : GeometricPoint (V), s.hom default = genericPoint (V) →
      Mono ((G s).map ((H (-1:ℤ)).map ((P).ι.map f)))) :
    (U).extensionProduct (O) K := by
  obtain ⟨L,i,b,dist⟩ := distinguished_cocone_triangle₁ f
  let D := Triangle.mk i f b
  let E := (P).ι.mapTriangle.obj D
  let T := DerivedCategory.Plus.ι.mapTriangle.obj E
  have dist' := (P).ι.map_distinguished D dist
  have d := DerivedCategory.Plus.ι.map_distinguished E dist'
  have mono : Mono ((H (-1:ℤ)).map E.mor₁) := by
    change Mono ((DerivedCategory.homologyFunctor (A₀) (-1)).map T.mor₁)
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T d (-2) (-1) (by decide)]
    exact (DerivedCategory.Plus.isZero_homology_of_isGE Y.obj (-1) (-2) (by decide)).eq_zero_of_src _
  have left := planePerverseTruncation_of_genericVanishing_allDegrees k Λ L (by
    intro s hs
    have h := inj s hs
    let α := (G s).map ((H (-1:ℤ)).map E.mor₁)
    let β := (G s).map ((H (-1:ℤ)).map E.mor₂)
    have : Mono β := h
    have : Mono α := inferInstanceAs (Mono ((G s).map ((H (-1:ℤ)).map E.mor₁)))
    have z : α ≫ β = 0 := by
      simp only [α,β,←Functor.map_comp, comp_distTriang_mor_zero₁₂ E dist',Functor.map_zero]
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [←cancel_mono α,←cancel_mono β,Category.assoc, z, comp_zero, zero_comp, zero_comp])
  have h : ((U).extensionProduct (O)).extensionProduct (O) K := ⟨L,Y,i,f,b,dist,left,right⟩
  rw [ObjectProperty.extensionProduct_assoc] at h
  exact ObjectProperty.monotone_extensionProduct_right (U)
    (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) K h

/-- A lisse comparison in degree −1 suffices on the plane. It only has
to inject on geometric generic H⁻¹. In particular the source may have
arbitrary H⁰ and arbitrary extension data in all ordinary degrees. -/
theorem planePerverseTruncation_of_lisseGenericInjection (K : (P).FullSubcategory)
    (M : A₀) (hc : IsConstructibleEtaleModule Λ M) (Q : ModuleCat.{1} Λ → Prop)
    (loc : Stacks.ConstantSheaf.IsLocallyConstantWith Λ (V).smallEtaleTopology Q M)
    (f : K.obj ⟶ (DerivedCategory.Plus.singleFunctor (A₀) (-1)).obj M)
    (inj : ∀ s : GeometricPoint (V), s.hom default = genericPoint (V) →
      Mono ((G s).map ((H (-1:ℤ)).map f))) : (U).extensionProduct (O) K := by
  let M' := (DerivedCategory.Plus.singleFunctor (A₀) (-1)).obj M
  have ge : M'.IsGE (-1) := inferInstanceAs (((DerivedCategory.Plus.singleFunctor (A₀) (-1)).obj M).IsGE (-1))
  have le : M'.IsLE (-1) := inferInstanceAs (((DerivedCategory.Plus.singleFunctor (A₀) (-1)).obj M).IsLE (-1))
  let C := IsConstructibleEtaleModule (X := (V)) Λ
  have : C.IsSerreClass := constructibleSerre Λ (V)
  let Y : (P).FullSubcategory := ⟨M',⟨⟨⟨-1,(DerivedCategory.Plus.isGE_iff M' (-1)).mp ge⟩,
    ⟨-1,(DerivedCategory.Plus.isLE_iff M' (-1)).mp le⟩⟩,by
      intro i
      rcases lt_trichotomy i (-1) with hi|hi|hi
      · exact C.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isGE M' (-1) i hi)
      · subst i
        exact C.prop_of_iso ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso
          (C := (A₀)) (-1)).app M).symm hc
      · exact C.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isLE M' (-1) i hi)⟩⟩
  let g : K ⟶ Y := ObjectProperty.homMk f
  apply planePerverseTruncation_of_genericInjection k Λ g _ ge inj
  intro X a hx
  apply (P).ι.map_injective
  rw [Functor.map_zero]
  exact vectorLisseMinusOne_hom_eq_zero k 2 Λ (by decide) M Q loc X hx _

end DimensionGrowth.Fourier
