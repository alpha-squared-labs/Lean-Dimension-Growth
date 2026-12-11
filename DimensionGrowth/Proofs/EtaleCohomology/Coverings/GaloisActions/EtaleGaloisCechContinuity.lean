/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisChartSections
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCechInjectiveModules
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck
/-! Positive Čech exactness after geometric base change, for a finite
family of affine charts defined over the ground field. The comparison is made
on every intersection, with the restrictions from the finite-stage diagram. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleField
namespace DimensionGrowth.EtaleCech
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}}
private theorem affine_etale_iso {U V : X.Etale} (e : U ≅ V) [IsAffine V.left] : IsAffine U.left :=
  let i := (Scheme.Etale.forget X ⋙ Over.forget X).mapIso e
  @isAffine_of_isAffineHom U.left V.left i.hom (inferInstanceAs (IsAffineHom i.hom)) inferInstance
theorem affine_etale_finProduct [IsAffine X] (n : ℕ) (V : Fin n → X.Etale)
    (aff : ∀ i, IsAffine (V i).left) : IsAffine (∏ᶜ V).left := by
  induction n with
  | zero =>
    let h := isLimitEquivIsTerminalOfIsEmpty _ _ (limit.isLimit (Discrete.functor V))
    let b : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun U ↦ toBase U) (fun _ f ↦ eq_toBase f)
    exact @affine_etale_iso _ _ _ (h.uniqueUpToIso b) (inferInstanceAs (IsAffine X))
  | succ n ih =>
    let W := ∏ᶜ fun j : Fin n ↦ V j.succ
    have : IsAffine W.left := ih _ (fun j ↦ aff j.succ)
    have : IsAffine (V 0).left := aff 0
    let p := coverProduct_isPullback (V 0) W
    have : IsAffine ((V 0) ⨯ W).left := by
      have : IsAffine (pullback (show (V 0).left ⟶ X from (V 0).hom) (show W.left ⟶ X from W.hom)) := inferInstance
      exact @isAffine_of_isAffineHom _ _ p.isoPullback.hom (inferInstanceAs (IsAffineHom p.isoPullback.hom)) this
    let l := extendFanIsLimit V (limit.isLimit _) (prodIsProd (V 0) W)
    exact @affine_etale_iso _ _ _ ((limit.isLimit (Discrete.functor V)).conePointUniqueUpToIso l) ‹IsAffine ((V 0) ⨯ W).left›

variable {R : Type} [CommRing R]
variable (K : Type) [Field K] (f : X ⟶ Spec (CommRingCat.of K)) (I : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
def chartStageEvalIso (j : ((FiniteGaloisIntermediateField K (SeparableClosure K))ᵒᵖ)ᵒᵖ) :
    let T := (etaleGaloisTower K f).obj j.unop
    chartStagePresheaf K f I ⋙ (evaluation _ (ModuleCat.{0} R)).obj j ≅
      (etaleBaseChange T.hom).op ⋙ (stageSite T).op ⋙ I.obj := by
  let T := (etaleGaloisTower K f).obj j.unop
  refine NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {U V} a ↦ ?_)
  change I.obj.map (pairedMap a.unop (𝟙 T)).op ≫ 𝟙 _ =
    𝟙 _ ≫ I.obj.map ((stageSite T).map ((etaleBaseChange T.hom).map a.unop)).op
  rw [Category.id_comp,Category.comp_id]
  apply congrArg (fun t : pairedChart V.unop T ⟶ pairedChart U.unop T ↦ I.obj.map t.op)
  apply paired_ext
  · rw [pairedMap_first]
    exact MorphismProperty.Over.Hom.ext (pullback.lift_fst ..).symm
  · rw [pairedMap_second,Category.comp_id]
    exact MorphismProperty.Over.Hom.ext (pullback.lift_snd ..).symm

variable {α : Type} [Finite α] (U : α → X.Etale)
omit [Finite α] in
theorem arithmeticChartCech_exact [Injective I] (j : ((FiniteGaloisIntermediateField K (SeparableClosure K))ᵒᵖ)ᵒᵖ) (n : ℕ) :
    ((cechComplexFunctor U).obj (chartStagePresheaf K f I ⋙ (evaluation _ (ModuleCat.{0} R)).obj j)).ExactAt (n+1) := by
  let T := (etaleGaloisTower K f).obj j.unop
  let adj : stageSite T ⊣ etaleBaseChange T.hom :=
    MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ T.hom T.prop trivial
  let e := ((sheafToPresheaf _ _).mapIso ((adj.sheafPullbackIso (ModuleCat.{0} R) T.left.smallEtaleTopology X.smallEtaleTopology).app I))
  have G := etaleStage_exact T I (fun a ↦ (etaleBaseChange T.hom).obj (U a)) n
  have hp := (Functor.exactAt_cechComplexFunctor_obj_comp_iff (etaleBaseChange T.hom) U
    ((arithmeticPullback T.hom (ModuleCat.{0} R)).obj I).obj (fun _ _ ↦ inferInstance) (n+1)).2 G
  let iso := chartStageEvalIso K f I j ≪≫ (Functor.isoWhiskerLeft (etaleBaseChange T.hom).op e.symm)
  exact (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).mapIso iso).hom _).2 hp

theorem geometricChartCech_exact [IsAffine X] [∀ a, IsAffine (U a).left] [Injective I] (n : ℕ) :
    ((cechComplexFunctor (fun a ↦ (etaleBaseChange (etaleGaloisCone K f).pt.hom).obj (U a))).obj ((arithmeticPullback (etaleGaloisCone K f).pt.hom (ModuleCat.{0} R)).obj I).obj).ExactAt (n+1) := by
  let h := chartStagesComparison K f I
  let P := chartStagePresheaf K f I ⋙ colim
  have hex : ((cechComplexFunctor U).obj P).ExactAt (n+1) :=
    filteredCech_exact U (chartStagePresheaf K f I) (n+1) (fun j ↦ arithmeticChartCech_exact K f I U j n)
  have (m : ℕ) (a : Fin (m+1) → α) : IsAffine (∏ᶜ fun j ↦ U (a j)).left :=
    affine_etale_finProduct _ _ (fun _ ↦ inferInstance)
  have (m : ℕ) : IsIso (((cechComplexFunctor U).map h).f m) := by
    rw [cechComplexFunctor_map_f]
    exact Pi.map_isIso _
  have : IsIso ((cechComplexFunctor U).map h) := HomologicalComplex.Hom.isIso_of_components _
  have hz := (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).map h) (n+1)).1 hex
  exact (Functor.exactAt_cechComplexFunctor_obj_comp_iff (etaleBaseChange (etaleGaloisCone K f).pt.hom) U ((arithmeticPullback (etaleGaloisCone K f).pt.hom (ModuleCat.{0} R)).obj I).obj (fun _ _ ↦ inferInstance) _).1 hz
end DimensionGrowth.EtaleCech
