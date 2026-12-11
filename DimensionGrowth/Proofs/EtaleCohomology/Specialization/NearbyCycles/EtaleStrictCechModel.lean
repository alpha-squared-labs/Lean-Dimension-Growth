/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictStageCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineCechAcyclic
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCechIsoTransport

/-! Finite affine Čech tests on the inverse limit with the original injective
coefficients restricted to one common étale stage. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleField
namespace DimensionGrowth.EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] IsCofiltered.isConnected
variable {J : Type} [SmallCategory J] [IsCofiltered J] {X : Scheme.{0}}
    (D : J ⥤ X.Etale) (c : Cone (D ⋙ Scheme.Etale.forget X)) (lim : IsLimit c)
    [aff : ∀ i : J, IsAffine (D.obj i).left] {R : Type} [CommRing R]
    (I : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) [Injective I]
local notation "M" => ModuleCat.{0} R
local notation "G" => (arithmeticPullback c.pt.hom M).obj I
include lim aff in
/-- A finite family of affine charts and its full Čech complex descend to a common
étale stage in the following sense. On the limit the complex is obtained from the
base-changed family and the inverse image of an injective on that stage. -/
theorem etaleLimit_injectiveCechModel {α : Type} [Finite α] (W : α → c.pt.left.Etale) [∀ a, IsAffine (W a).left] :
    ∃ (i : J) (N : α → (D.obj i).left.Etale), (∀ a, IsAffine (N a).left) ∧
      Injective ((chartRestriction R (D.obj i)).obj I) ∧
      let q := (c.π.app i).left
      let P := (chartRestriction R (D.obj i)).obj I
      Nonempty (((cechComplexFunctor W).obj (G).obj) ≅
        (cechComplexFunctor (fun a ↦ (etaleBaseChange q).obj (N a))).obj ((arithmeticPullback q M).obj P).obj) := by
  classical
  let E := (D ⋙ Scheme.Etale.forget X) ⋙ Over.forget X
  let C₀ := (Over.forget X).mapCone c
  have : ∀ j : J, IsAffine (E.obj j) := aff
  have hE (_ : α) (i : J) : IsAffine (E.obj i) := aff i
  have hmap (_ : α) {i j : J} (g : i ⟶ j) : IsAffineHom (E.map g) := by
    have := aff i
    have := aff j
    exact isAffineHom_of_isAffine _
  obtain ⟨i,models⟩ := affineLimit_etaleFamily_descends (ha := hE) (hm := hmap) (fun _ : α ↦ E) (fun _ ↦ C₀)
    (fun _ ↦ isLimitOfPreserves (Over.forget X) lim) W
  choose N hN e using models
  let T := D.obj i
  let q := (c.π.app i).left
  let P := (chartRestriction R T).obj I
  have inj := injective_etaleStage T I
  have : Injective P := Injective.of_iso ((chartRestrictionIso R T).app I) inj
  have := stageSectionTranspose_isIso c.pt.hom T q (Over.w (c.π.app i)) I
  let t := asIso (stageSectionTranspose c.pt.hom T q (Over.w (c.π.app i)) I)
  let W' := fun a ↦ (etaleBaseChange q).obj (N a)
  let g : FormalCoproduct.mk _ W' ⟶ FormalCoproduct.mk _ W := ⟨id,fun a ↦ (e a).some.hom⟩
  have : IsIso (cechComplexMap (G).obj g) := isIso_cechComplexMap (G).obj (fun a ↦ (e a).some.hom) (fun _ _ ↦ by infer_instance)
  exact ⟨i,N,hN,‹Injective P›,⟨asIso (cechComplexMap (G).obj g) ≪≫
    (cechComplexFunctor W').mapIso ((sheafToPresheaf _ _).mapIso t.symm)⟩⟩
end DimensionGrowth.EtaleCech
