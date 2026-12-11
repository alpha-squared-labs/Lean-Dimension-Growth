/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomCoefficientChange
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomStalk

/-! The transition between the geometric stalks of the actual internal Hom
sheaves is determined by the usual reduction of the value of a functional. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleLinearHom

variable {S : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L]
variable (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology)

theorem commonGermRepresentatives (F G : ModSheaf S R) (x : fibre Φ F) (z : fibre Φ G) :
    ∃ (U : S.Etale) (y : Φ.fiber.obj U) (s : F.obj.obj (op U)) (t : G.obj.obj (op U)),
      Φ.toPresheafFiber U y F.obj s = x ∧ Φ.toPresheafFiber U y G.obj t = z := by
  obtain ⟨U,y,s,rfl⟩ := Φ.toPresheafFiber_jointly_surjective x
  let o := Φ.presheafFiberOverIso y G.obj
  obtain ⟨V,v,t,ht⟩ := (Φ.over y).toPresheafFiber_jointly_surjective (P := (G.over U).obj) (o.inv z)
  have mapPoint := (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber y v.val).mp v.property
  refine ⟨V.left,v.val,F.obj.map V.hom.op s,t,?_,?_⟩
  · exact (ConcreteCategory.congr_hom (Φ.toPresheafFiber_w V.hom v.val F.obj) s).trans
      (congrArg (fun w ↦ Φ.toPresheafFiber U w F.obj s) mapPoint)
  · exact (ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberOverIso_hom y G.obj V v) t).symm.trans
      ((congrArg (fun w ↦ o.hom w) ht).trans (Iso.inv_hom_id_apply o z))

theorem fibreHomMap_apply_germs (F G : ModSheaf S R) {U : S.Etale} (y : Φ.fiber.obj U)
    (l : smallSection F G U) (x : F.obj.obj (op U)) :
    fibreHomMap F G Φ (Φ.toPresheafFiber U y (linearHomSheaf F G).obj l)
        (Φ.toPresheafFiber U y F.obj x) =
      Φ.toPresheafFiber U y G.obj (evaluateLocal F G U x l) := by
  rw [fibreHomMap_germ F G Φ y l]
  exact ConcreteCategory.congr_hom (mapOnFibre_germ F G Φ y (sectionsEquiv F G U l)
    (Over.mk (𝟙 U)) (identityLift Φ y)) x

variable (h : R →+* L) {F G : ModSheaf S R} {F' G' : ModSheaf S L}
  (a : F ⟶ (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj F')
  (b : G ⟶ (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj G')
  [IsIso (extendSheafMap h a)]

/-- Evaluate a reduced functional at a reduced vector. This is the reduction
of the original value on the same geometric stalk. -/
theorem changeLinearHomSheaf_stalk_eval (z : fibre Φ (linearHomSheaf F G)) (x : fibre Φ F) :
    fibreHomMap F' G' Φ (semilinearStalkMap h (changeLinearHomSheaf h a b) Φ z)
        (semilinearStalkMap h a Φ x) =
      semilinearStalkMap h b Φ (fibreHomMap F G Φ z x) := by
  obtain ⟨U,y,s,l,rfl,rfl⟩ := commonGermRepresentatives Φ F (linearHomSheaf F G) x z
  rw [semilinearStalkMap_germ, semilinearStalkMap_germ]
  let l' : smallSection F' G' U := (changeLinearHomSheaf h a b).hom.app (op U) l
  let s' : F'.obj.obj (op U) := a.hom.app (op U) s
  exact (fibreHomMap_apply_germs Φ F' G' y l' s').trans
    ((congrArg (fun v : G'.obj.obj (op U) ↦ Φ.toPresheafFiber U y G'.obj v)
      (changeLinearHomSheaf_evaluate h a b U s l)).trans
        ((semilinearStalkMap_germ h b Φ y (evaluateLocal F G U s l)).symm.trans
          (congrArg (fun t : fibre Φ G ↦ semilinearStalkMap h b Φ t)
            (fibreHomMap_apply_germs Φ F G y l s).symm)))

end DimensionGrowth.EtaleLinearHom
