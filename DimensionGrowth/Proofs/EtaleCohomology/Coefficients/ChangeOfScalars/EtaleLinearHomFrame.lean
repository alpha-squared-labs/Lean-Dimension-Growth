/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHom
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.StdBasis

/-! Local coordinates of the internal Hom from a rank-two module sheaf. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleLinearHom
variable {S : Scheme.{0}} {R : Type} [CommRing R]

attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
  ArtinSchreierTwist.sliceLocallyBijective

/-- A natural family on an étale slice is determined by its value over the identity. -/
def constEval (U : S.Etale) (G : ModSheaf S R) (M : ModuleCat.{0} R) :
    ((Functor.const (Over U)ᵒᵖ).obj M ⟶ (G.over U).obj) ≃ (M ⟶ G.obj.obj (op U)) where
  toFun a := a.app (op (Over.mk (𝟙 U)))
  invFun a :=
    { app V := a ≫ G.obj.map V.unop.hom.op
      naturality := by
        intro V W f
        have w := Over.w f.unop
        change 𝟙 _ ≫ (a ≫ G.obj.map W.unop.hom.op) =
          (a ≫ G.obj.map V.unop.hom.op) ≫ G.obj.map f.unop.left.op
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp, ← op_comp, w] }
  left_inv a := by
    apply NatTrans.ext
    funext V
    let i : V.unop ⟶ Over.mk (𝟙 U) := Over.homMk V.unop.hom
    exact (a.naturality i.op).symm.trans (Category.id_comp _)
  right_inv a := by
    change a ≫ G.obj.map (𝟙 U).op = a
    simp

/-- Inside a module trivialization, maps out of the sheaf are precisely maps from
the constant module into the sections over the base of the slice. -/
def frameSectionEquiv (F G : ModSheaf S R) {M : ModuleCat.{0} R} {U : S.Etale}
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj M).over U) :
    smallSection F G U ≃ (M ⟶ G.obj.obj (op U)) := by
  let J := S.smallEtaleTopology
  let eqv := ((J.over U).W_of_isLocallyBijective (Sheaf.constToOver e)).homEquiv
    (G.over U).obj (G.over U).property
  exact (sectionsEquiv F G U).toEquiv.trans (Sheaf.homEquiv.trans (eqv.trans (constEval U G M)))

/-- The section of a locally constant module determined by a vector in its local model. -/
abbrev frameSection (F : ModSheaf S R) {M : ModuleCat.{0} R} {U : S.Etale}
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj M).over U) (v : M) :
    F.obj.obj (op U) := (Sheaf.constToOver e).app (op (Over.mk (𝟙 U))) v

theorem frameSectionEquiv_apply (F G : ModSheaf S R) {M : ModuleCat.{0} R} {U : S.Etale}
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj M).over U)
    (x : smallSection F G U) (v : M) :
    frameSectionEquiv F G e x v = evaluateLocal F G U (frameSection F e v) x := rfl

private theorem constToOver_app (F : ModSheaf S R) {M : ModuleCat.{0} R} {U : S.Etale}
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj M).over U)
    (W : (Over U)ᵒᵖ) :
    (Sheaf.constToOver e).app W =
      (toSheafify S.smallEtaleTopology ((Functor.const S.Etaleᵒᵖ).obj M)).app (op W.unop.left) ≫
        e.inv.hom.app W := by
  have h : e.hom.hom.app W ≫ e.inv.hom.app W = 𝟙 _ := congr_app congr($(e.hom_inv_id).hom) W
  calc
    _ = ((Sheaf.constToOver e).app W ≫ e.hom.hom.app W) ≫ e.inv.hom.app W := by
      rw [Category.assoc, h, Category.comp_id]
    _ = _ := congrArg (fun z ↦ z ≫ e.inv.hom.app W) (Sheaf.constToOver_comp_hom_app e W)

theorem frameSection_restrict (F : ModSheaf S R) {M : ModuleCat.{0} R} {U V : S.Etale}
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj M).over U)
    (f : V ⟶ U) (v : M) :
    frameSection F (Sheaf.overIsoRestrict e f) v = F.obj.map f.op (frameSection F e v) := by
  let Y := (Over.map f).obj (Over.mk (𝟙 V))
  let i : Y ⟶ Over.mk (𝟙 U) := Over.homMk Y.hom
  have h := (Sheaf.constToOver e).naturality_apply i.op v
  change (Sheaf.constToOver (Sheaf.overIsoRestrict e f)).app (op (Over.mk (𝟙 V))) v = _
  rw [constToOver_app F, Sheaf.overIsoRestrict_inv_hom_app]
  change ((toSheafify S.smallEtaleTopology ((Functor.const S.Etaleᵒᵖ).obj M)).app (op Y.left) ≫
    e.inv.hom.app (op Y)) v = _
  rw [← constToOver_app F]
  change (Sheaf.constToOver e).app (op Y) v = F.obj.map (𝟙 V ≫ f).op (frameSection F e v) at h
  simpa only [Category.id_comp] using h

/-- Coordinates of a local functional in a chosen basis of the constant model. -/
def frameBasisEquiv (F G : ModSheaf S R) {M : ModuleCat.{0} R} {U : S.Etale}
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj M).over U)
    {ι : Type} (b : Module.Basis ι R M) : smallSection F G U ≃ (ι → G.obj.obj (op U)) :=
  (frameSectionEquiv F G e).trans (ModuleCat.homEquiv.trans (b.constr R).symm.toEquiv)

theorem frameBasisEquiv_apply (F G : ModSheaf S R) {M : ModuleCat.{0} R} {U : S.Etale}
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj M).over U)
    {ι : Type} (b : Module.Basis ι R M) (x : smallSection F G U) (i : ι) :
    frameBasisEquiv F G e b x i = evaluateLocal F G U (frameSection F e (b i)) x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the two basis vectors identifies the restricted Hom sheaf with
the biproduct of two copies of the target. -/
def framePairIso (F G : ModSheaf S R) {M : ModuleCat.{0} R} {U : S.Etale}
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj M).over U)
    (b : Module.Basis (Fin 2) R M) :
    (linearHomSheaf F G).over U ≅ G.over U ⊞ G.over U := by
  let D := G.over U
  let J := S.smallEtaleTopology.over U
  let ev (i : Fin 2) := evaluateOver F G U (frameSection F e (b i))
  let t := biprod.lift (ev 0) (ev 1)
  have hi (W : (Over U)ᵒᵖ) : IsIso (t.hom.app W) := by
    let E := sheafToPresheaf J (ModuleCat.{0} R) ⋙ ((evaluation _ (ModuleCat.{0} R)).obj W)
    let N := E.obj D
    have : PreservesBinaryBiproduct D D E := preservesBinaryBiproduct_of_preservesBinaryProduct E
    let iso : E.obj (D ⊞ D) ≅ ModuleCat.of R (N × N) := E.mapBiprod D D ≪≫ ModuleCat.biprodIsoProd N N
    let k := E.map t ≫ iso.hom
    have proj0 : k ≫ ModuleCat.ofHom (LinearMap.fst R N N) = E.map (ev 0) := by
      dsimp only [k,iso,Iso.trans_hom]
      rw [← ModuleCat.biprodIsoProd_inv_comp_fst]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.mapBiprod_hom]
      refine (congrArg (fun z ↦ E.map t ≫ z) (biprod.lift_fst (E.map (biprod.fst : D ⊞ D ⟶ D)) (E.map (biprod.snd : D ⊞ D ⟶ D)))).trans ?_
      exact (E.map_comp t (biprod.fst : D ⊞ D ⟶ D)).symm.trans (congrArg E.map (biprod.lift_fst (ev 0) (ev 1)))
    have proj1 : k ≫ ModuleCat.ofHom (LinearMap.snd R N N) = E.map (ev 1) := by
      dsimp only [k,iso,Iso.trans_hom]
      rw [← ModuleCat.biprodIsoProd_inv_comp_snd]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.mapBiprod_hom]
      refine (congrArg (fun z ↦ E.map t ≫ z) (biprod.lift_snd (E.map (biprod.fst : D ⊞ D ⟶ D)) (E.map (biprod.snd : D ⊞ D ⟶ D)))).trans ?_
      exact (E.map_comp t (biprod.snd : D ⊞ D ⟶ D)).symm.trans (congrArg E.map (biprod.lift_snd (ev 0) (ev 1)))
    let a := frameBasisEquiv F G (Sheaf.overIsoRestrict e W.unop.hom) b
    have hk : (fun x ↦ k x) = (a.trans (finTwoArrowEquiv _)) := by
      funext x
      apply Prod.ext
      · have h := ConcreteCategory.congr_hom proj0 x
        change (k x).1 = evaluateLocal F G _ (F.obj.map W.unop.hom.op (frameSection F e (b 0))) x at h
        exact h.trans (by rw [← frameSection_restrict]; rfl)
      · have h := ConcreteCategory.congr_hom proj1 x
        change (k x).2 = evaluateLocal F G _ (F.obj.map W.unop.hom.op (frameSection F e (b 1))) x at h
        exact h.trans (by rw [← frameSection_restrict]; rfl)
    have : IsIso k := (ConcreteCategory.isIso_iff_bijective k).mpr (by
      change Function.Bijective (fun x ↦ k x)
      rw [hk]
      exact Equiv.bijective _)
    exact IsIso.of_isIso_comp_right (E.map t) iso.hom
  have : IsIso ((sheafToPresheaf J (ModuleCat R)).map t) := NatIso.isIso_of_isIso_app t.hom
  have : IsIso t := isIso_of_reflects_iso t (sheafToPresheaf J (ModuleCat R))
  exact asIso t


/-- Having a basis of two vectors is preserved under transport by module isomorphisms. -/
abbrev HasRankTwo (M : ModuleCat.{0} R) := Nonempty (Module.Basis (Fin 2) R M)

/-- On a common trivialization, two copies of the target module give the
local model of the internal Hom from a rank-two locally free sheaf. -/
theorem linearHomSheaf_locally (F G : ModSheaf S R) (P Q : ObjectProperty (ModuleCat.{0} R))
    (pair : ∀ N, P N → Q (ModuleCat.of R (N × N)))
    (hF : F.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo)
    (hG : G.IsLocallyConstantIn S.smallEtaleTopology P) :
    (linearHomSheaf F G).IsLocallyConstantIn S.smallEtaleTopology Q := by
  let J := S.smallEtaleTopology
  rw [Sheaf.isLocallyConstantIn_iff] at hF hG ⊢
  intro X
  refine J.superset_covering ?_ (J.intersection_covering (hF X) (hG X))
  rintro U f ⟨hf,hg⟩
  obtain ⟨M,⟨b⟩,⟨e⟩⟩ := (Sheaf.locallyConstantSieve_apply _ F f).mp hf
  obtain ⟨N,hN,⟨g⟩⟩ := (Sheaf.locallyConstantSieve_apply _ G f).mp hg
  apply (Sheaf.locallyConstantSieve_apply _ _ f).mpr
  let C := constantSheaf (J.over U) (ModuleCat.{0} R)
  have : PreservesBinaryBiproduct N N C := preservesBinaryBiproduct_of_preservesBinaryProduct C
  let g' := g ≪≫ (ArtinSchreierTwist.restrictConstant U N).symm
  exact ⟨ModuleCat.of R (N × N),pair N hN,⟨
    framePairIso F G e b ≪≫ biprod.mapIso g' g' ≪≫ (C.mapBiprod N N).symm ≪≫
      C.mapIso (ModuleCat.biprodIsoProd N N) ≪≫ ArtinSchreierTwist.restrictConstant U _⟩⟩

/-- A twist of the dual by a locally free line again has rank two. -/
theorem linearHomSheaf_rankTwo (F G : ModSheaf S R)
    (hF : F.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo)
    (hG : G.IsLocallyConstantIn S.smallEtaleTopology (fun N ↦ Nonempty (N ≅ ModuleCat.of R R))) :
    (linearHomSheaf F G).IsLocallyConstantIn S.smallEtaleTopology HasRankTwo :=
  linearHomSheaf_locally F G _ _ (fun _ ⟨e⟩ ↦
    ⟨(Pi.basisFun R (Fin 2)).map ((LinearEquiv.finTwoArrow R R).trans
      (e.symm.toLinearEquiv.prodCongr e.symm.toLinearEquiv))⟩) hF hG

end DimensionGrowth.EtaleLinearHom
