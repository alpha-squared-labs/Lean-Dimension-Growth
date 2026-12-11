/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneSheetFunctionDeck
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DelignePermutationValueStalk
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneSheetFunctionGerms

/-! A finite, locally enumerated étale cover represents its own sheaf of
coefficient-valued functions. The comparison is the graph-indicator map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ S)
local notation "pt" => Scheme.pointSmallEtale p
variable (V : S.Etale) [IsFinite V.hom] {R : Type} [CommRing R] (M : ModuleCat.{0} R)
local notation "F" => (smallCoverFunctions V M).obj
local notation "source" => (permutationValuePresheaf V).obj M
local notation "mapF" => (pt).presheafFiber.map (sheetFunctionsPresheaf V M)
local notation "ξ" => (default : Spec (.of Ω))

omit [IsFinite V.hom] in
theorem sheetFibrePair_graph (U : S.Etale) (x : (pt).fiber.obj U) (v : (pt).fiber.obj V) (a : U ⟶ V) :
    sheetChart U V (sheetFibrePair p x v ξ) ∈ Set.range (prod.lift (𝟙 U) a).left ↔
      v = (pt).fiber.map a x := by
  let q := sheetFibrePair p x v ≫ sheetChart U V
  let fst := (prod.fst : U ⨯ V ⟶ U)
  let snd := (prod.snd : U ⨯ V ⟶ V)
  have f : q ≫ fst.left = x.left := by
    change (_ ≫ (coverProduct_isPullback U V).isoPullback.inv) ≫ _ = _
    rw [Category.assoc,(coverProduct_isPullback U V).isoPullback_inv_fst]
    exact pullback.lift_fst ..
  have g : q ≫ snd.left = v.left := by
    change (_ ≫ (coverProduct_isPullback U V).isoPullback.inv) ≫ _ = _
    rw [Category.assoc,(coverProduct_isPullback U V).isoPullback_inv_snd]
    exact pullback.lift_snd ..
  let w : (pt).fiber.obj (U ⨯ V) := Over.homMk q (by
    change q ≫ (U ⨯ V).hom = p
    rw [← MorphismProperty.Over.w fst,← Category.assoc,f]
    exact Over.w x)
  have first : (pt).fiber.map fst w = x := Over.OverMorphism.ext f
  have second : (pt).fiber.map snd w = v := Over.OverMorphism.ext g
  have h := coverGraph_geometricPoint p a w
  change q ξ ∈ Set.range (prod.lift (𝟙 U) a).left ↔ (pt).fiber.map snd w = (pt).fiber.map a ((pt).fiber.map fst w) at h
  rwa [first,second] at h

open scoped Classical in
theorem sheetGermAt_evaluate (v t : (pt).fiber.obj V) (m : M) :
    evaluateCoverGerm p V M t ((mapF) (sheetGermAt (pt) V M v m)) = if t = v then m else 0 := by
  let j := shrinkYonedaObjObjEquiv.{0}.symm (𝟙 V)
  change evaluateCoverGerm p V M t ((mapF) ((pt).toPresheafFiber V v (source) (Finsupp.single j m))) = _
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_apply]
  refine (evaluateCoverGerm_section p V M V v t (sheetFunctionsAt V M V (Finsupp.single j m))).trans ?_
  change sheetFunctionsAt V M V (Finsupp.single j m) (sheetFibrePair p v t ξ) = _
  rw [sheetFunctionsAt_single,show shrinkYonedaObjObjEquiv j = 𝟙 V from shrinkYonedaObjObjEquiv.apply_symm_apply _]
  simp only [sheetIndicator,LinearMap.coe_mk,AddHom.coe_mk,LocallyConstant.indicator_apply_eq_if,
    sheetFibrePair_graph,Functor.map_id_apply]
  rfl

/-- In the coordinates indexed by geometric lifts, the comparison sends each
summand to the characteristic function of precisely that lift. -/
theorem sheetFunctionsStalk_isIso [Finite ((pt).fiber.obj V)] : IsIso (mapF) := by
  classical
  let E := (permutationValueStalkIso (pt) V M).toLinearEquiv
  let L := Finsupp.linearEquivFunOnFinite R M ((pt).fiber.obj V)
  let e := E.trans L
  let v : ↑(((pt).presheafFiber (A := ModuleCat.{0} R)).obj (F)) →ₗ[R] ((pt).fiber.obj V → M) :=
    LinearMap.pi (fun t ↦ (evaluateCoverGerm p V M t).hom)
  have inj : Function.Injective v := (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun b h ↦
    coverGerm_zero_of_evaluations p V M b (fun t ↦ congrFun h t))))
  have coord : v.comp ((mapF).hom.comp E.symm.toLinearMap) = L.toLinearMap := by
    apply Finsupp.lhom_ext
    intro t m
    funext u
    change evaluateCoverGerm p V M u ((mapF) ((Finsupp.lsum R (sheetGermAt (pt) V M)) (Finsupp.single t m))) =
      Finsupp.single t m u
    rw [Finsupp.lsum_single,sheetGermAt_evaluate]
    by_cases h : u = t
    · subst u
      simp
    · simp [h]
  have eq (a : ↑(((pt).presheafFiber (A := ModuleCat.{0} R)).obj (source))) : v ((mapF) a) = e a := by
    have atA := LinearMap.congr_fun coord (E a)
    change v ((mapF) (E.symm (E a))) = _ at atA
    rwa [E.symm_apply_apply] at atA
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨fun a b h ↦ e.injective ((eq a).symm.trans ((congrArg v h).trans (eq b))),fun b ↦ ?_⟩
  exact ⟨e.symm (v b),inj ((eq _).trans (e.apply_symm_apply _))⟩

theorem permutationToCoverFunctions_isIso {T : S.Etale} {I : Type} [Finite I]
    (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V)) (enum : enumeratesCoverSheets V sheet) :
    IsIso (permutationToCoverFunctions V M) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms (ModuleCat.{0} R)).isIso_iff _).mpr
  rintro ⟨_,⟨z⟩⟩
  let P := Scheme.pointSmallEtale (geometricPoint z)
  obtain ⟨t,ht⟩ := surj z
  obtain ⟨x,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective (geometricPoint z) (geometricPoint_image z) T ⟨t,ht⟩
  have : Finite (P.fiber.obj V) := Finite.of_equiv I (Equiv.ofBijective _ (enum z x))
  let a := toSheafify S.smallEtaleTopology (source)
  let b := permutationToCoverFunctions V M
  have : IsIso (P.presheafFiber.map a ≫ P.presheafFiber.map b.hom) := by
    rw [← Functor.map_comp,permutationToCoverFunctions_unit]
    exact sheetFunctionsStalk_isIso (geometricPoint z) V M
  exact IsIso.of_isIso_comp_left (P.presheafFiber.map a) (P.presheafFiber.map b.hom)

end DimensionGrowth.Deligne
