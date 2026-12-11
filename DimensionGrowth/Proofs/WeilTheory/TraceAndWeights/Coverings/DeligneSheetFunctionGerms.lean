/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneSheetFunctionComparison

/-! Evaluation of a germ of the direct image on every geometric sheet. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ S)
local notation "pt" => Scheme.pointSmallEtale p
variable {U V : S.Etale}

def sheetFibrePair (x : (pt).fiber.obj U) (v : (pt).fiber.obj V) : Spec (.of Ω) ⟶ pullback U.hom V.hom :=
  pullback.lift x.left v.left ((Over.w x).trans (Over.w v).symm)

theorem sheetFibrePair_restrict (x : (pt).fiber.obj U) (v : (pt).fiber.obj V) {T : S.Etale} (h : U ⟶ T) :
    sheetFibrePair p x v ≫ ((etaleBaseChange V.hom).map h).left =
      sheetFibrePair p ((pt).fiber.map h x) v := by
  apply pullback.hom_ext
  · change (_ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
    rw [Category.assoc,pullback.lift_fst]
    simp only [sheetFibrePair,pullback.lift_fst_assoc,pullback.lift_fst]
    rfl
  · change (_ ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ = _
    simp only [Category.assoc,pullback.lift_snd,sheetFibrePair]

variable (V) [IsFinite V.hom] {R : Type} [CommRing R] (M : ModuleCat.{0} R)
local notation "F" => (smallCoverFunctions V M).obj
local notation "bc" => etaleBaseChange V.hom
local notation "ξ" => (default : Spec (.of Ω))

def evaluateCoverGerm (v : (pt).fiber.obj V) : (pt).presheafFiber.obj (F) ⟶ M :=
  (pt).presheafFiberDesc (P := F) (fun U x ↦ ModuleCat.ofHom
    (LocallyConstant.evalₗ R (sheetFibrePair p x v ξ))) (by
    intro U W h x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change LocallyConstant ↥(pullback W.hom V.hom : Scheme) M at f
    exact congrArg (fun z ↦ f z) (congrArg (fun t : Spec (.of Ω) ⟶ pullback W.hom V.hom ↦ t ξ)
      (sheetFibrePair_restrict p x v h)))

omit [IsFinite V.hom] in
theorem evaluateCoverGerm_section (U : S.Etale) (x : (pt).fiber.obj U) (v : (pt).fiber.obj V)
    (a : LocallyConstant ↥(pullback U.hom V.hom : Scheme) M) :
    evaluateCoverGerm p V M v ((pt).toPresheafFiber U x (F) a) = a (sheetFibrePair p x v ξ) := by
  change ((pt).toPresheafFiber U x (F) ≫ evaluateCoverGerm p V M v) a = _
  unfold evaluateCoverGerm
  rw [(pt).toPresheafFiber_presheafFiberDesc _ _ U x]
  rfl

theorem coverGerm_zero_of_evaluations (b : ↑(((pt).presheafFiber (A := ModuleCat.{0} R)).obj (F)))
    (zero : ∀ v, evaluateCoverGerm p V M v b = 0) : b = 0 := by
  obtain ⟨U,x,a,ha⟩ := (pt).toPresheafFiber_jointly_surjective (P := F) b
  change LocallyConstant ↥(pullback U.hom V.hom : Scheme) M at a
  let π := pullback.fst U.hom V.hom
  let Z : Set ↥(pullback U.hom V.hom : Scheme) := {z | a z = 0}ᶜ
  let D : U.left.Opens := ⟨(π '' Z)ᶜ,(π.isClosedMap _ (a.isLocallyConstant.isClopen_fiber 0).isOpen.isClosed_compl).isOpen_compl⟩
  have mem : x.left ξ ∈ D := by
    rintro ⟨w,hn,hw⟩
    obtain ⟨q,hq,hval⟩ := Scheme.exists_fac_of_etale_of_isSepClosed π x.left w hw
    let v : (pt).fiber.obj V := Over.homMk (q ≫ pullback.snd U.hom V.hom) (by
      change (q ≫ pullback.snd U.hom V.hom) ≫ V.hom = p
      rw [Category.assoc,← pullback.condition,← Category.assoc,show q ≫ pullback.fst U.hom V.hom = x.left from hq]
      exact Over.w x)
    have pair : sheetFibrePair p x v = q := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst ..).trans hq.symm
      · exact pullback.lift_snd ..
    apply hn
    have ev := (evaluateCoverGerm_section p V M U x v a).symm.trans ((congrArg (evaluateCoverGerm p V M v) ha).trans (zero v))
    rwa [pair,hval] at ev
  let W := Scheme.Etale.mk (D.ι ≫ U.hom)
  let h : W ⟶ U := MorphismProperty.Over.homMk D.ι rfl
  let y := liftPointToOpen D.ι x.left (show x.left ξ ∈ Set.range D.ι from ⟨⟨_,mem⟩,rfl⟩)
  have fac : y ≫ D.ι = x.left := liftPointToOpen_fac _ _ _
  let w : (pt).fiber.obj W := Over.homMk y (by change y ≫ D.ι ≫ U.hom = p; rw [← Category.assoc,fac]; exact Over.w x)
  have ew : (pt).fiber.map h w = x := Over.OverMorphism.ext fac
  have rest : (F).map h.op a = 0 := by
    apply LocallyConstant.ext
    intro z
    change a (((bc).map h).left z) = 0
    by_contra hn
    have inside := (pullback.fst W.hom V.hom z).property
    apply inside
    exact ⟨_,hn,congrArg (fun q : pullback W.hom V.hom ⟶ U.left ↦ q z) (pullback.lift_fst ..)⟩
  rw [← ha,← ew,← (pt).toPresheafFiber_w_apply,rest,map_zero]

end DimensionGrowth.Deligne
