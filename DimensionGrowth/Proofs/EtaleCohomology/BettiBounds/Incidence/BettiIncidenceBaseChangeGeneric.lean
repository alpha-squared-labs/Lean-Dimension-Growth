/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SeparableExtensionHigherBaseChange
public import StacksFrontier.AlgebraicGeometry.StalkAffineNhdsLimit.Preimage
public import Mathlib.AlgebraicGeometry.FunctionField

/-! Specialization of higher direct images to the function field of the
hyperplane parameter chart. Restriction to the local scheme of a parameter
point is a limit of open base changes. At the generic point of an integral
chart this gives base change to its function field. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Opposite

universe u

namespace DimensionGrowth.BettiIncidenceBaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Neighbourhoods (D : Scheme.{u}) (s : D) :=
  OrderDual {W : D.Opens // s ∈ W ∧ IsAffineOpen W}

private def nhdsEquiv (D : Scheme.{u}) (s : D) : (Neighbourhoods D s)ᵒᵖ ≌ AffineOpenNhds D s where
  functor.obj W := ⟨⟨W.unop.val, W.unop.property.1⟩, W.unop.property.2⟩
  functor.map a := ObjectProperty.homMk (homOfLE (leOfHom a.unop))
  inverse.obj W := op (show Neighbourhoods D s from ⟨W.opens, W.mem_opens, W.property⟩)
  inverse.map a := (homOfLE (show _ ≤ _ from AffineOpenNhds.opens_le a)).op
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)

private instance (D : Scheme.{u}) (s : D) : IsDirected (Neighbourhoods D s) (· ≤ ·) where
  directed U V := by
    obtain ⟨W, h⟩ := exists_affineOpenNhds_le D s (⟨U.val ⊓ V.val, U.property.1, V.property.1⟩)
    change W.obj.val ≤ U.val ⊓ V.val at h
    exact ⟨⟨W.opens, W.mem_opens, W.property⟩, h.trans inf_le_left, h.trans inf_le_right⟩

private instance (D : Scheme.{u}) (s : D) : Nonempty (Neighbourhoods D s) :=
  let W : AffineOpenNhds D s := Classical.choice inferInstance
  ⟨⟨W.opens, W.mem_opens, W.property⟩⟩

section Parameter

variable {T S D : Scheme.{u}} (f : T ⟶ S) (t : S ⟶ D) (s : D)

private abbrev system (t : S ⟶ D) (s : D) :=
  (nhdsEquiv D s).functor ⋙ preimageAffineOpenNhdsDiagram t s

private theorem restriction_naturality {W W' : D.Opens} (h : W ≤ W') :
    T.homOfLE (Scheme.Hom.preimage_mono (f ≫ t) h) ≫
      f.resLE (t ⁻¹ᵁ W') ((f ≫ t) ⁻¹ᵁ W') le_rfl =
        f.resLE (t ⁻¹ᵁ W) ((f ≫ t) ⁻¹ᵁ W) le_rfl ≫ S.homOfLE (Scheme.Hom.preimage_mono t h) := by
  rw [← cancel_mono (t ⁻¹ᵁ W').ι]
  simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι]

private def restrictions : system (f ≫ t) s ⟶ system t s where
  app W := f.resLE (t ⁻¹ᵁ ((nhdsEquiv D s).functor.obj W).opens)
    ((f ≫ t) ⁻¹ᵁ ((nhdsEquiv D s).functor.obj W).opens) le_rfl
  naturality _ _ a := restriction_naturality f t (AffineOpenNhds.opens_le ((nhdsEquiv D s).functor.map a))


private abbrev localCone (t : S ⟶ D) (s : D) :=
  (preimageSpecStalkCone t s).whisker (nhdsEquiv D s).functor

private def localLimit (t : S ⟶ D) (s : D) : IsLimit (localCone t s) :=
  (IsLimit.whiskerEquivalenceEquiv (nhdsEquiv D s)) (isLimitPreimageSpecStalkCone t s)

/-- The morphism between the canonical fibers over the parameter local ring. -/
def localRestriction :=
  pullback.map (f ≫ t) (D.fromSpecStalk s) t (D.fromSpecStalk s) f (𝟙 _) (𝟙 _)
    (by simp) (by simp)

@[reassoc]
theorem localRestriction_fst :
    localRestriction f t s ≫ pullback.fst t (D.fromSpecStalk s) =
      pullback.fst (f ≫ t) (D.fromSpecStalk s) ≫ f :=
  pullback.lift_fst _ _ _

/-- Restricting a map to a parameter local ring gives a cartesian square. -/
theorem localRestriction_isPullback :
    IsPullback (localRestriction f t s) (pullback.fst (f ≫ t) (D.fromSpecStalk s))
      (pullback.fst t (D.fromSpecStalk s)) f := by
  refine IsPullback.of_right ?_ (localRestriction_fst f t s) (IsPullback.of_hasPullback t _).flip
  simpa [localRestriction, Category.assoc] using (IsPullback.of_hasPullback (f ≫ t) (D.fromSpecStalk s)).flip

/-- Higher direct image commutes with base change to any parameter local ring. -/
theorem baseChange_local [IsAffine D] [QuasiCompact f] [QuasiSeparated f]
    (F : Sheaf (smallEtaleTopology T) Ab.{u+1}) (q : ℕ) :
    IsIso ((higherBaseChangeMapAb (pullback.fst t (D.fromSpecStalk s)) f
      (localRestriction f t s) (pullback.fst (f ≫ t) (D.fromSpecStalk s))
      (localRestriction_fst f t s) q).app F) := by
  let aff {X : Scheme.{u}} (a : X ⟶ D) {i j : (Neighbourhoods D s)ᵒᵖ} (e : i ⟶ j) :
      IsAffineHom ((system a s).map e) :=
    isAffineHom_preimageAffineOpenNhdsDiagram_map a s ((nhdsEquiv D s).functor.map e)
  let et {i j : (Neighbourhoods D s)ᵒᵖ} (e : i ⟶ j) : Etale ((system t s).map e) :=
    inferInstanceAs (Etale (S.homOfLE (Scheme.Hom.preimage_mono t (AffineOpenNhds.opens_le ((nhdsEquiv D s).functor.map e)))))
  let ι (W : (Neighbourhoods D s)ᵒᵖ) := (t ⁻¹ᵁ ((nhdsEquiv D s).functor.obj W).opens).ι
  let ι' (W : (Neighbourhoods D s)ᵒᵖ) := ((f ≫ t) ⁻¹ᵁ ((nhdsEquiv D s).functor.obj W).opens).ι
  have sq (W : (Neighbourhoods D s)ᵒᵖ) :
      IsPullback ((restrictions f t s).app W) (ι' W) (ι W) f := by
    let U := t ⁻¹ᵁ ((nhdsEquiv D s).functor.obj W).opens
    change IsPullback (f.resLE U (f ⁻¹ᵁ U) le_rfl) (f ⁻¹ᵁ U).ι U.ι f
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact isPullback_morphismRestrict f U
  let (W : (Neighbourhoods D s)ᵒᵖ) : QuasiCompact ((restrictions f t s).app W) :=
    MorphismProperty.of_isPullback (sq W).flip inferInstance
  let (W : (Neighbourhoods D s)ᵒᵖ) : QuasiSeparated ((restrictions f t s).app W) :=
    MorphismProperty.of_isPullback (sq W).flip inferInstance
  let (W : (Neighbourhoods D s)ᵒᵖ) : Etale (ι W) := inferInstanceAs (Etale (t ⁻¹ᵁ ((nhdsEquiv D s).functor.obj W).opens).ι)
  have tr {i j : (Neighbourhoods D s)ᵒᵖ} (e : i ⟶ j) :
      IsPullback ((restrictions f t s).app i) ((system (f ≫ t) s).map e)
        ((system t s).map e) ((restrictions f t s).app j) := by
    refine IsPullback.of_bot ?_ ((restrictions f t s).naturality e).symm (sq j)
    have hT : (system (f ≫ t) s).map e ≫ ι' j = ι' i :=
      preimageAffineOpenNhdsDiagram_map_ι (f ≫ t) s ((nhdsEquiv D s).functor.map e)
    have hS : (system t s).map e ≫ ι j = ι i :=
      preimageAffineOpenNhdsDiagram_map_ι t s ((nhdsEquiv D s).functor.map e)
    exact hT ▸ hS ▸ sq i

  let morph := LimitHigherDirectImage.limitMorphism (restrictions f t s)
    (localCone (f ≫ t) s) (localCone t s) (localLimit t s)
  have eq : morph = localRestriction f t s := by
    apply (localLimit t s).hom_ext
    intro W
    rw [LimitHigherDirectImage.limitMorphism_comp_π]
    apply (cancel_mono (ι W)).mp
    have hT : (localCone (f ≫ t) s).π.app W ≫ ι' W = _ :=
      preimageSpecStalkLeg_ι (f ≫ t) s ((nhdsEquiv D s).functor.obj W)
    have hS : (localCone t s).π.app W ≫ ι W = _ :=
      preimageSpecStalkLeg_ι t s ((nhdsEquiv D s).functor.obj W)
    rw [Category.assoc, (sq W).w, ← Category.assoc, hT, Category.assoc, hS, localRestriction_fst]


  have comm : morph ≫ pullback.fst t (D.fromSpecStalk s) = _ := eq ▸ localRestriction_fst f t s
  apply (SeparableBaseChange.isIso_higherBaseChangeMapAb_app_congr_h _ f _ eq _ _ q F).mp
  exact SeparableBaseChange.isIso_higherBaseChangeMapAb_of_etale_system (restrictions f t s)
    (localLimit (f ≫ t) s) (localLimit t s) f ι ι'
    (fun a => preimageAffineOpenNhdsDiagram_map_ι (f ≫ t) s ((nhdsEquiv D s).functor.map a))
    _ (fun i => preimageSpecStalkLeg_ι t s _) _ (fun i => preimageSpecStalkLeg_ι (f ≫ t) s _)
    sq tr ⟨⊤, trivial, isAffineOpen_top D⟩ (fun W => show W.val ≤ (⊤ : D.Opens) from le_top) comm F q

section GenericPoint

variable [IsAffine D] [IsIntegral D] [QuasiCompact f] [QuasiSeparated f]
  (K : Type u) [Field K] [Algebra D.functionField K] [Algebra.IsSeparable D.functionField K]
local notation "η" => genericPoint D
local notation "g" => D.fromSpecStalk η
local notation "pS" => pullback.fst t g
local notation "pT" => pullback.fst (f ≫ t) g
local notation "h" => localRestriction f t η
local notation "π" => pullback.snd t g
local notation "e" => Spec.map (CommRingCat.ofHom (algebraMap D.functionField K))
local notation "sS" => pullback.snd e π
local notation "sT" => pullback.snd e (h ≫ π)
local notation "r" => SeparableBaseChange.baseChangeMap π h e

/-- Base change to the geometric generic fiber: first take the parameter
function field, then any separable algebraic extension, in particular a
separable closure. Both maps are the canonical higher direct image maps. -/
theorem geometricGenericExchange (F : Sheaf T.smallEtaleTopology Ab.{u+1}) (q : ℕ) :
    IsIso ((higherBaseChangeMapAb (sS ≫ pS) f r (sT ≫ pT)
      (smallEtaleRectangle_comm f h r pS sS pT sT (localRestriction_fst f t η)
        (SeparableBaseChange.isPullback_baseChangeMap π h e).w) q).app F) := by
  have sq := localRestriction_isPullback f t η
  let : QuasiCompact h := MorphismProperty.of_isPullback sq.flip inferInstance
  let : QuasiSeparated h := MorphismProperty.of_isPullback sq.flip inferInstance
  apply isIso_higherBaseChangeMapAb_app_of_paste
  · exact baseChange_local f t η F q
  · exact SeparableBaseChange.isIso_higherBaseChangeMapAb D.functionField K π h _ q

end GenericPoint

end Parameter

end DimensionGrowth.BettiIncidenceBaseChange
