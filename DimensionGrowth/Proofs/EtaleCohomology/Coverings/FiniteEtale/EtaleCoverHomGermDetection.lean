/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverMatrixUnits

/-! Injectivity of the evaluation of the stalk of internal Hom from a
permutation module. A finite list of genuine sheets gives simultaneous
étale neighbourhoods on which all the columns of a germ vanish. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections
open EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify

variable {S : Scheme.{0}} {R : Type} [CommRing R] {V : S.Etale} (G : ModSheaf S R)
local notation "J" => S.smallEtaleTopology
local notation "Pv" => coverPermutationSheaf R V
local notation "H" => linearHomSheaf Pv G

/-- Vanishing on the named sheets on a slice forces a local linear map
to vanish when their geometric germs exhaust each fibre of the cover. -/
theorem coverHomSection_zero {U : S.Etale} {I : Type} (sheet : I → (U ⟶ V))
    (labels : ∀ (s : S) (y : (Scheme.pointSmallEtale (geometricPoint s)).fiber.obj U),
      Function.Surjective (fun i ↦ (Scheme.pointSmallEtale (geometricPoint s)).fiber.map (sheet i) y))
    (l : smallSection Pv G U) (van : ∀ i, evaluateLocal Pv G U (coverBasisSection R (sheet i)) l = 0) :
    l = 0 := by
  let f := sectionsEquiv Pv G U l
  apply (sectionsEquiv Pv G U).injective
  rw [map_zero]
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).over U).jointlyFaithful (ModuleCat.{0} R)).map_injective
  rintro ⟨_,⟨⟨⟨_,⟨s⟩⟩,y⟩⟩⟩
  let Φ := Scheme.pointSmallEtale (geometricPoint s)
  let ev := mapOnFibre Pv G Φ y f
  let e := permutationFibre R Φ V
  have entryZero (v : Φ.fiber.obj V) : ev (e.inv (ModuleCat.freeMk v)) = 0 := by
    obtain ⟨i,rfl⟩ := labels s y v
    let t := coverBasisSection R (sheet i)
    have basis : e.inv (ModuleCat.freeMk (Φ.fiber.map (sheet i) y)) = Φ.toPresheafFiber U y (Pv).obj t := by
      apply e.toLinearEquiv.injective
      exact (e.toLinearEquiv.apply_symm_apply _).trans ((permutationFibre_basis R Φ _).symm.trans
        (congrArg e.hom (coverBasisSection_germ R Φ (sheet i) y).symm))
    rw [basis]
    have h := ConcreteCategory.congr_hom (mapOnFibre_germ Pv G Φ y f (Over.mk (𝟙 U)) (identityLift Φ y)) t
    exact h.trans ((congrArg (Φ.toPresheafFiber U y G.obj) (van i)).trans (map_zero _))
  have zero : ev = 0 := by
    apply (cancel_epi e.inv).mp
    apply ModuleCat.free_hom_ext
    intro v
    exact entryZero v
  apply (cancel_epi (Φ.presheafFiberOverIso y (Pv).obj).inv).mp
  apply (cancel_mono (Φ.presheafFiberOverIso y G.obj).hom).mp
  change (_ ≫ (Φ.over y).presheafFiber.map f.hom) ≫ _ = _
  rw [Category.assoc]
  exact zero.trans (by simp)

theorem evaluateLocal_restriction {U W : S.Etale} (i : W ⟶ U)
    (x : (Pv).obj.obj (op U)) (l : smallSection Pv G U) :
    evaluateLocal Pv G W ((Pv).obj.map i.op x) ((H).obj.map i.op l) =
      G.obj.map i.op (evaluateLocal Pv G U x l) := by
  let f := sectionsEquiv Pv G U l
  let a : (Over.map i).obj (Over.mk (𝟙 W)) ⟶ Over.mk (𝟙 U) := Over.homMk i
  change ((sectionsEquiv Pv G W ((sectionsEquiv Pv G W).symm (restrictLinear Pv G i f))).hom.app
    (op (Over.mk (𝟙 W)))) _ = _
  rw [LinearEquiv.apply_symm_apply]
  exact f.hom.naturality_apply a.op x

/-- Restricting a fibre enumeration along two arrows keeps it surjective. -/
theorem coverLabels_restrict {C : Type*} [Category* C] (F : C ⥤ Type) {T W U D : C}
    (g : T ⟶ W) (f : W ⟶ U) {I : Type} (sheet : I → (U ⟶ D))
    (surj : ∀ y : F.obj U, Function.Surjective (fun i ↦ F.map (sheet i) y)) (y : F.obj T) :
    Function.Surjective (fun i ↦ F.map (g ≫ f ≫ sheet i) y) := by
  intro v
  obtain ⟨i,hi⟩ := surj (F.map f (F.map g y)) v
  exact ⟨i, (F.map_comp_apply g (f ≫ sheet i) y).trans ((F.map_comp_apply f (sheet i) _).trans hi)⟩

/-- A finite set of actual sheets above a pointed splitting cover suffices
for injectivity of the canonical stalk-of-Hom comparison. -/
theorem coverHomFibre_injective (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology) {U : S.Etale} (y : Φ.fiber.obj U)
    {I : Type} [Finite I] (sheet : I → (U ⟶ V))
    (labels : ∀ (s : S) (y : (Scheme.pointSmallEtale (geometricPoint s)).fiber.obj U),
      Function.Surjective (fun i ↦ (Scheme.pointSmallEtale (geometricPoint s)).fiber.map (sheet i) y)) :
    Function.Injective (fibreHomMap Pv G Φ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let o := Φ.presheafFiberOverIso y (H).obj
  obtain ⟨W,w,l,hl⟩ := (Φ.over y).toPresheafFiber_jointly_surjective (P := ((H).over U).obj) (o.inv z)
  have rep : Φ.toPresheafFiber W.left w.val (H).obj l = z :=
    (ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberOverIso_hom y (H).obj W w) l).symm.trans
      ((congrArg (fun x ↦ o.hom x) hl).trans (Iso.inv_hom_id_apply o z))
  let generator (i : I) := coverBasisSection R (W.hom ≫ sheet i)
  let entry (i : I) := evaluateLocal Pv G W.left (generator i) l
  have germ (i : I) : Φ.toPresheafFiber W.left w.val G.obj (entry i) =
      Φ.toPresheafFiber W.left w.val G.obj 0 := by
    let f := sectionsEquiv Pv G W.left l
    have em := (fibreHomMap_germ Pv G Φ w.val l).symm.trans ((congrArg (fibreHomMap Pv G Φ) rep).trans hz)
    have t := ConcreteCategory.congr_hom (mapOnFibre_germ Pv G Φ w.val f (Over.mk (𝟙 W.left))
      (identityLift Φ w.val)) (generator i)
    exact t.symm.trans ((ConcreteCategory.congr_hom em _).trans (map_zero _).symm)
  obtain ⟨T,g,t,eq,null⟩ := commonEquations G Φ w.val entry (fun _ ↦ 0) germ
  have lzero : (H).obj.map g.op l = 0 := by
    refine coverHomSection_zero G (fun i ↦ g ≫ W.hom ≫ sheet i) ?_ _ ?_
    · intro s a
      exact coverLabels_restrict (Scheme.pointSmallEtale (geometricPoint s)).fiber g W.hom sheet (labels s) a
    · intro i
      rw [← coverBasisSection_restrict, evaluateLocal_restriction]
      exact (null i).trans (map_zero _)
  exact rep.symm.trans ((congrArg (fun u ↦ Φ.toPresheafFiber W.left u (H).obj l) eq.symm).trans
    ((ConcreteCategory.congr_hom (Φ.toPresheafFiber_w g t (H).obj) l).symm.trans
      ((congrArg (Φ.toPresheafFiber T t (H).obj) lzero).trans (map_zero _))))

end DimensionGrowth.EtaleCompactSections
