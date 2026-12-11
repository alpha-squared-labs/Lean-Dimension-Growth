/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! The étale sheaf of linear homomorphisms. Smallness follows from the
conservative family of geometric points and the sheaf condition from descent
for morphisms of sheaves. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleLinearHom

variable {S : Scheme.{0}} {R : Type} [CommRing R]
/-- Module sheaves in the coefficient universe on the small étale site. -/
abbrev ModSheaf (S : Scheme.{0}) (R : Type) [CommRing R] := Sheaf S.smallEtaleTopology (ModuleCat.{0} R)

attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify

/-- A small conservative family of geometric fibres detects homomorphisms on each slice. -/
instance smallHomOnSlice (U : S.Etale) (F G : Sheaf (S.smallEtaleTopology.over U) (ModuleCat.{0} R)) : Small.{0} (F ⟶ G) := by
  let P (x : S) := Scheme.pointSmallEtale (EtaleCompactSections.geometricPoint x)
  let germ (f : F ⟶ G) (x : S) (a : (P x).fiber.obj U) := ((P x).over a).sheafFiber.map f
  apply small_of_injective (f := germ)
  intro f g h
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).over U).jointlyFaithful (ModuleCat.{0} R)).map_injective
  rintro ⟨_,⟨⟨⟨_,⟨x⟩⟩,a⟩⟩⟩
  exact congrFun (congrFun h x) a

variable (F G : ModSheaf S R)

/-- Local linear morphisms are all sheaf morphisms over the given étale object. -/
abbrev localMaps (U : S.Etale) := F.over U ⟶ G.over U

/-- Restriction of local module homomorphisms to a further étale slice. -/
def restrictLinear {U V : S.Etale} (f : V ⟶ U) : localMaps F G U →ₗ[R] localMaps F G V where
  toFun a := (S.smallEtaleTopology.overMapPullback (ModuleCat R) f).map a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev smallSection (U : S.Etale) := Shrink.{0} (localMaps F G U)
abbrev sectionsEquiv (U : S.Etale) := Shrink.linearEquiv.{0} R (localMaps F G U)

/-- The module-valued presheaf of local homomorphisms. -/
def linearHomPresheaf : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R where
  obj U := ModuleCat.of R (smallSection F G U.unop)
  map f := ModuleCat.ofHom ((sectionsEquiv F G _).symm.toLinearMap.comp
    ((restrictLinear F G f.unop).comp (sectionsEquiv F G _).toLinearMap))
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply (sectionsEquiv F G U.unop).injective
    exact (LinearEquiv.apply_symm_apply ..).trans (ConcreteCategory.congr_hom ((sheafHom' F G).map_id U) _)
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply (sectionsEquiv F G _).injective
    let e := sectionsEquiv F G
    change e Z.unop ((e Z.unop).symm (restrictLinear F G (f ≫ g).unop (e X.unop s))) =
      e Z.unop ((e Z.unop).symm (restrictLinear F G g.unop (e Y.unop
        ((e Y.unop).symm (restrictLinear F G f.unop (e X.unop s))))))
    simp only [LinearEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom ((sheafHom' F G).map_comp f g) _

theorem linearHomPresheaf_isSheaf : Presheaf.IsSheaf S.smallEtaleTopology (linearHomPresheaf F G) := by
  let T := linearHomPresheaf F G ⋙ forget (ModuleCat R)
  have ht : Presieve.IsSheaf S.smallEtaleTopology T := by
    refine (Presieve.isSheaf_iff_of_nat_equiv (P₁ := T) (P₂ := sheafHom' F G)
      (fun {_} ↦ (sectionsEquiv F G _).toEquiv) (fun {_ _} f x ↦ ?_)).mpr
      ((isSheaf_iff_isSheaf_of_type ..).mp (sheafHom F G).property)
    exact (sectionsEquiv F G _).apply_symm_apply _
  have hc := (isSheaf_iff_isSheaf_of_type S.smallEtaleTopology T).mpr ht
  rw [Presheaf.isSheaf_iff_isLimit] at hc ⊢
  refine fun X D hD ↦ (hc D hD).map fun h ↦ ?_
  apply isLimitOfReflects (forget₂ (ModuleCat R) AddCommGrpCat.{0})
  exact isLimitOfReflects (forget AddCommGrpCat.{0}) h

/-- The internal linear Hom, with sections in the same universe as the coefficients. -/
def linearHomSheaf : ModSheaf S R := ⟨linearHomPresheaf F G,linearHomPresheaf_isSheaf F G⟩

/-- A local linear map can be evaluated on any specified local section. -/
def evaluateLocal (U : S.Etale) (s : F.obj.obj (op U)) : smallSection F G U →ₗ[R] G.obj.obj (op U) where
  toFun f := ((sectionsEquiv F G U f).hom.app (op (Over.mk (𝟙 U)))) s
  map_add' x y := by
    rw [map_add];rfl
  map_smul' r v := by
    rw [map_smul];rfl

/-- Evaluation commutes with restriction to each further étale object. -/
def evaluateOver (U : S.Etale) (s : F.obj.obj (op U)) : (linearHomSheaf F G).over U ⟶ G.over U := by
  refine ⟨{ app := fun V ↦ ModuleCat.ofHom (evaluateLocal F G _ (F.obj.map V.unop.hom.op s)), naturality := ?_ }⟩
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z := sectionsEquiv F G V.unop.left x
  let m := f.unop.left
  let i : Over.mk m ⟶ Over.mk (𝟙 V.unop.left) := Over.homMk m
  have eq := z.hom.naturality_apply i.op (F.obj.map V.unop.hom.op s)
  change ((sectionsEquiv F G W.unop.left ((sectionsEquiv F G W.unop.left).symm
    (restrictLinear F G m z))).hom.app (op (Over.mk (𝟙 W.unop.left)))) (F.obj.map W.unop.hom.op s) = _
  rw [LinearEquiv.apply_symm_apply]
  have wm : m ≫ V.unop.hom = W.unop.hom := Over.w f.unop
  have fs : F.obj.map W.unop.hom.op s = F.obj.map m.op (F.obj.map V.unop.hom.op s) := by
    rw [← Functor.map_comp_apply, ← op_comp,wm]
  rw [fs]
  exact eq

end DimensionGrowth.EtaleLinearHom
