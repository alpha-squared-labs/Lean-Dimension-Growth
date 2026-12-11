/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricCechExact
/-! Descent of an affine chart together with the composite geometric-fibre projection. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of K))
  (U : (geometricFibreCone K f).pt.Etale) [IsAffine U.left]

theorem geometricChart_overFiniteField :
    ∃ (i : (FiniteGaloisIntermediateField K (SeparableClosure K))ᵒᵖ)
      (V : ((etaleGaloisTower K f).obj i).left.Etale) (_ : IsAffine V.left)
      (e : U.left ≅ (geometricFibreCone i.unop (V.hom ≫ stageGround K i.unop f)).pt),
      U.hom ≫ (etaleGaloisCone K f).pt.hom =
        e.hom ≫ (etaleGaloisCone i.unop (V.hom ≫ stageGround K i.unop f)).pt.hom ≫
          ((stageSite ((etaleGaloisTower K f).obj i)).obj V).hom := by
  obtain ⟨i,V,aff,⟨iso⟩⟩ := geometricFibre_etaleObject_descends K f U
  let L := i.unop
  let T := (etaleGaloisTower K f).obj i
  let q := stageProjection K f i
  let g := stageGround K L f
  let b := Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L)))
  let e := stageGeometricOver K L f
  let t := e.hom ≫ pullback.fst b g
  have es : e.hom ≫ pullback.snd b g = q := stageGeometricOver_snd K L f
  have sq : IsPullback t q b g := IsPullback.of_iso_pullback ⟨by
    change (e.hom ≫ pullback.fst b g) ≫ b = q ≫ g
    rw [Category.assoc,pullback.condition,← Category.assoc,es]⟩ e rfl es
  let d : U ≅ (etaleBaseChange q).obj V := iso.symm
  let a := d.hom.left ≫ pullback.fst V.hom q
  have ds : d.hom.left ≫ pullback.snd V.hom q = U.hom := MorphismProperty.Over.w d.hom
  have da : a ≫ V.hom = U.hom ≫ q := by
    change (d.hom.left ≫ pullback.fst _ _) ≫ V.hom = _
    rw [Category.assoc,pullback.condition,← Category.assoc,ds]
  let de := (Scheme.Etale.forget _ ⋙ Over.forget _).mapIso d
  have su : IsPullback a U.hom V.hom q := IsPullback.of_iso_pullback ⟨da⟩ de rfl ds
  let whole := su.flip.paste_horiz sq
  refine ⟨i,V,aff,whole.isoPullback,?_⟩
  change U.hom ≫ _ = whole.isoPullback.hom ≫ pullback.snd b (V.hom ≫ g) ≫ V.hom ≫ T.hom
  rw [← Category.assoc,whole.isoPullback_hom_snd,← Category.assoc,da,Category.assoc,stageProjection_over]

end DimensionGrowth.EtaleField
