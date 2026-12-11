/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSemilinearBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomFrame

/-! Coefficient change for the internal Hom of module sheaves. A functional
followed by the coefficient map on its target factors uniquely through a
source which is the extension of scalars. The factorization is compatible
with restriction on the entire small étale site. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ChangeOfRings
namespace DimensionGrowth.EtaleLinearHom

attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
  ArtinSchreierTwist.sliceLocallyBijective

variable {S : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)
variable {F G : ModSheaf S R} {F' G' : ModSheaf S L}
local notation "J" => Scheme.smallEtaleTopology S
set_option quotPrecheck false in
local notation "D" => ModuleCat.restrictScalars.{0} h
set_option quotPrecheck false in
local notation "E" => ModuleCat.extendScalars.{0,0,0} h

variable (a : F ⟶ (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj F')
  [IsIso (extendSheafMap h a)]

/-- On every slice, the extended presheaf of the source presents the new source
as its sheafification. This also applies when the scalar map is a quotient. -/
theorem extendedSectionMap_sliceW (U : S.Etale) :
    ((J).over U).W (Functor.whiskerLeft (Over.forget U).op (extendSectionMap h a)) := by
  have hw : (J).W (extendSectionMap h a) := by
    rw [← extendSheafMap_unit]
    exact (J).W.comp_mem _ _ ((J).W_toSheafify _)
      (((J).W_sheafToPresheaf_map_iff_isIso (extendSheafMap h a)).2 inferInstance)
  obtain ⟨hi,hs⟩ := ((J).W_iff_isLocallyBijective _).1 hw
  exact (((J).over U).W_iff_isLocallyBijective _).2
    ⟨Presheaf.isLocallyInjective_whisker _ J (Over.forget U) _, Presheaf.isLocallySurjective_whisker _ J (Over.forget U) _⟩

def localExtensionHomEquiv (U : S.Etale) (N : ModSheaf S L) :
    (F'.over U ⟶ N.over U) ≃ (F.over U ⟶ ((sheafCompose J D).obj N).over U) := by
  let w := (extendedSectionMap_sliceW h a U).homEquiv (N.over U).obj (N.over U).property
  let adj := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} h).whiskerRight (Over U)ᵒᵖ
  exact (Sheaf.homEquiv (X := F'.over U) (Y := N.over U)).trans
    (w.trans ((adj.homEquiv (F.over U).obj (N.over U).obj).trans
      (Sheaf.homEquiv (X := F.over U) (Y := ((sheafCompose J D).obj N).over U)).symm))

theorem localExtensionHomEquiv_apply {U : S.Etale} (N : ModSheaf S L) (l : F'.over U ⟶ N.over U)
    (X : Over U) (s : F.obj.obj (op X.left)) :
    ((localExtensionHomEquiv h a U N l).hom.app (op X)) s =
      l.hom.app (op X) ((a.hom.app (op X.left)) s) := by
  change (l.hom.app (op X)) (extendModuleMap h (a.hom.app (op X.left)) ((1:L) ⊗ₜ[R,h] s)) = _
  rw [extendModuleMap_one]

theorem localExtensionHom_ext {U : S.Etale} {N : ModSheaf S L} {l l' : F'.over U ⟶ N.over U}
    (eq : ∀ (X : Over U) (s : F.obj.obj (op X.left)),
      l.hom.app (op X) (a.hom.app _ s) = l'.hom.app (op X) (a.hom.app _ s)) : l = l' := by
  apply (localExtensionHomEquiv h a U N).injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact (localExtensionHomEquiv_apply h a N l X.unop s).trans
    ((eq X.unop s).trans (localExtensionHomEquiv_apply h a N l' X.unop s).symm)

variable (b : G ⟶ (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj G')

/-- Descend a restricted functional after applying the specified map on the target. -/
def changeLocalFunctional {U : S.Etale} (l : localMaps F G U) : localMaps F' G' U :=
  (localExtensionHomEquiv h a U G').symm (l ≫ ((J).overPullback _ U).map b)

theorem changeLocalFunctional_apply {U : S.Etale} (l : localMaps F G U)
    (X : Over U) (s : F.obj.obj (op X.left)) :
    (changeLocalFunctional h a b l).hom.app (op X) (a.hom.app (op X.left) s) =
      b.hom.app (op X.left) (l.hom.app (op X) s) := by
  let e := localExtensionHomEquiv h a U G'
  let z := l ≫ ((J).overPullback _ U).map b
  exact (localExtensionHomEquiv_apply h a G' (e.symm z) X s).symm.trans
    (congrArg (fun q : F.over U ⟶ ((sheafCompose J D).obj G').over U ↦ q.hom.app (op X) s)
      (e.apply_symm_apply z))

def changeLocalFunctionalLinear (U : S.Etale) :
    localMaps F G U →ₛₗ[h] localMaps F' G' U where
  toFun := changeLocalFunctional h a b
  map_add' l m := by
    apply localExtensionHom_ext h a
    intro X s
    exact (changeLocalFunctional_apply h a b (l + m) X s).trans
      (((b.hom.app (op X.left)).hom.map_add (l.hom.app (op X) s) (m.hom.app (op X) s)).trans
        (congrArg₂ (· + ·) (changeLocalFunctional_apply h a b l X s).symm
          (changeLocalFunctional_apply h a b m X s).symm))
  map_smul' r l := by
    apply localExtensionHom_ext h a
    intro X s
    exact (changeLocalFunctional_apply h a b (r • l) X s).trans
      (((b.hom.app (op X.left)).hom.map_smul r (l.hom.app (op X) s)).trans
        (congrArg (h r • ·) (changeLocalFunctional_apply h a b l X s).symm))

theorem changeLocalFunctional_restrict {U V : S.Etale} (f : V ⟶ U) (l : localMaps F G U) :
    changeLocalFunctional h a b (restrictLinear F G f l) =
      restrictLinear F' G' f (changeLocalFunctional h a b l) := by
  apply localExtensionHom_ext h a
  intro X s
  exact (changeLocalFunctional_apply h a b _ X s).trans
    (changeLocalFunctional_apply h a b l ((Over.map f).obj X) s).symm

def changeHomSections (U : S.Etale) :
    (linearHomSheaf F G).obj.obj (op U) ⟶
      (D).obj ((linearHomSheaf F' G').obj.obj (op U)) :=
  ModuleCat.semilinearMapAddEquiv h _ _ ((sectionsEquiv F' G' U).symm.toLinearMap.comp
    ((changeLocalFunctionalLinear h a b U).comp (sectionsEquiv F G U).toLinearMap))

/-- The coefficient transition between the two actual internal Hom sheaves. -/
def changeLinearHomSheaf : linearHomSheaf F G ⟶ (sheafCompose J D).obj (linearHomSheaf F' G') := by
  refine ⟨{ app := fun U ↦ changeHomSections h a b U.unop, naturality := ?_ }⟩
  intro U V f
  ext x
  let t := sectionsEquiv F G
  let t' := sectionsEquiv F' G'
  let l := t U.unop x
  change (t' V.unop).symm (changeLocalFunctional h a b (t V.unop ((t V.unop).symm (restrictLinear F G f.unop l)))) =
    (t' V.unop).symm (restrictLinear F' G' f.unop (t' U.unop ((t' U.unop).symm (changeLocalFunctional h a b l))))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,changeLocalFunctional_restrict]

/-- Evaluation commutes with coefficient change on every pair of local sections. -/
theorem changeLinearHomSheaf_evaluate (U : S.Etale) (s : F.obj.obj (op U)) (l : smallSection F G U) :
    evaluateLocal F' G' U (a.hom.app (op U) s) ((changeLinearHomSheaf h a b).hom.app (op U) l) =
      b.hom.app (op U) (evaluateLocal F G U s l) := by
  let z := changeLocalFunctional h a b (sectionsEquiv F G U l)
  change (sectionsEquiv F' G' U ((sectionsEquiv F' G' U).symm z)).hom.app
    (op (Over.mk (𝟙 U))) _ = _
  rw [LinearEquiv.apply_symm_apply]
  exact changeLocalFunctional_apply h a b _ (Over.mk (𝟙 U)) s

end DimensionGrowth.EtaleLinearHom
