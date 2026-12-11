/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeGeneric
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.UniversalHomeomorphismLegs
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.PurelyInseparableField

/-! Transfer of the canonical exchange for a universal inclusion to its
restriction over the generic parameter. All the specialization maps in this
file are given by cartesian squares. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Opposite

namespace DimensionGrowth.BettiIncidenceBaseChange

universe u

/-- Transfer an exchange to a fiber when the two vertical direct images
commute with specialization. This is a statement about the canonical map. -/
theorem fiberExchange {P I X Z P' I' X' Z' : Scheme.{u}}
    (f : X ⟶ P) (fI : Z ⟶ I) (f' : X' ⟶ P') (fI' : Z' ⟶ I')
    (i : I ⟶ P) (v : Z ⟶ X) (w : fI ≫ i = v ≫ f)
    (i' : I' ⟶ P') (v' : Z' ⟶ X') (w' : fI' ≫ i' = v' ≫ f')
    (p : P' ⟶ P) (a : X' ⟶ X) (wp : f' ≫ p = a ≫ f)
    (pI : I' ⟶ I) (aI : Z' ⟶ Z) (wI : fI' ≫ pI = aI ≫ fI)
    (hi : pI ≫ i = i' ≫ p) (hv : aI ≫ v = v' ≫ a)
    (F : Sheaf X.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (univ : IsIso ((higherBaseChangeMapAb i f fI v w q).app F))
    (ambient : IsIso ((higherBaseChangeMapAb p f f' a wp q).app F))
    (section_ : IsIso ((higherBaseChangeMapAb pI fI fI' aI wI q).app ((smallEtalePullbackAb v).obj F))) :
    IsIso ((higherBaseChangeMapAb i' f' fI' v' w' q).app ((smallEtalePullbackAb a).obj F)) := by
  have r := isIso_higherBaseChangeMapAb_app_of_paste f fI fI' i pI v aI w wI q F univ section_
  apply isIso_higherBaseChangeMapAb_app_of_paste_left f f' fI' p i' a v' wp w' q F
  · exact (isIso_higherBaseChangeMapAb_app_congr f fI' hi hv _ _ q F).mp r
  · infer_instance

section Local

variable {P I X Z D : Scheme.{u}} (f : X ⟶ P) (fI : Z ⟶ I) (i : I ⟶ P) (v : Z ⟶ X)
  (sq : IsPullback fI v i f) (t : P ⟶ D) (s : D)
local notation "g" => D.fromSpecStalk s
local notation "az" => pullback.fst (fI ≫ i ≫ t) g
local notation "ax" => pullback.fst (f ≫ t) g
local notation "h" => localRestriction f t s
local notation "hI" => localRestriction fI (i ≫ t) s
local notation "ih" => localRestriction i t s

/-- The map of incidence sources induced by the commutative square before
localization. -/
def localSourceMap : pullback (fI ≫ i ≫ t) g ⟶ pullback (f ≫ t) g :=
  pullback.lift (az ≫ v) (pullback.snd _ _) (by
    rw [Category.assoc, ← sq.w_assoc, ← pullback.condition])

theorem localSourceMap_square :
    hI ≫ ih = localSourceMap f fI i v sq t s ≫ h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, localRestriction_fst_assoc, localRestriction_fst,
      localSourceMap, pullback.lift_fst_assoc]
    exact congrArg (fun z => az ≫ z) sq.w
  · simp [localRestriction, localSourceMap]

/-- The local-parameter square of an incidence pullback is still cartesian. -/
theorem localSourceMap_isPullback :
    IsPullback hI (localSourceMap f fI i v sq t s) ih h := by
  refine IsPullback.of_bot ?_ (localSourceMap_square f fI i v sq t s) (localRestriction_isPullback f t s)
  rw [localRestriction_fst i t s]
  have hv : localSourceMap f fI i v sq t s ≫ ax = az ≫ v := pullback.lift_fst _ _ _
  rw [hv]
  exact (localRestriction_isPullback fI (i ≫ t) s).paste_vert sq

/-- Exchange for the inclusion after restriction to the parameter local ring.
For an integral parameter scheme, taking its generic point gives the inclusion
of the hyperplane over the parameter function field. -/
theorem localIncidenceExchange [IsAffine D] [QuasiCompact f] [QuasiSeparated f]
    (F : Sheaf X.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (univ : IsIso ((higherBaseChangeMapAb i f fI v sq.w q).app F)) :
    IsIso ((higherBaseChangeMapAb ih h hI (localSourceMap f fI i v sq t s)
      (localSourceMap_square f fI i v sq t s) q).app ((smallEtalePullbackAb ax).obj F)) := by
  let : QuasiCompact fI := MorphismProperty.of_isPullback sq.flip inferInstance
  let : QuasiSeparated fI := MorphismProperty.of_isPullback sq.flip inferInstance
  exact fiberExchange f fI h hI i v sq.w ih _ (localSourceMap_square f fI i v sq t s)
    _ _ (localRestriction_fst f t s) _ _ (localRestriction_fst fI (i ≫ t) s)
    (localRestriction_fst i t s).symm (pullback.lift_fst _ _ _).symm F q univ
    (baseChange_local f t s F q) (baseChange_local fI (i ≫ t) s _ q)

end Local

section Geometric

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {P I X Z : Scheme.{u}} (f : X ⟶ P) (fI : Z ⟶ I) (i : I ⟶ P) (v : Z ⟶ X)
  (sq : IsPullback fI v i f) (t : P ⟶ Spec (.of k))
local notation "e" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "az" => pullback.snd e (fI ≫ i ≫ t)
local notation "ax" => pullback.snd e (f ≫ t)
local notation "h" => SeparableBaseChange.baseChangeMap t f e
local notation "hI" => SeparableBaseChange.baseChangeMap (i ≫ t) fI e
local notation "ih" => SeparableBaseChange.baseChangeMap t i e

/-- Scalar extension of the map on the incidence sources. -/
def geometricSourceMap : pullback e (fI ≫ i ≫ t) ⟶ pullback e (f ≫ t) :=
  pullback.lift (pullback.fst _ _) (az ≫ v) (by
    rw [Category.assoc, ← sq.w_assoc, ← pullback.condition])

theorem geometricSourceMap_square :
    hI ≫ ih = geometricSourceMap k K f fI i v sq t ≫ h := by
  apply pullback.hom_ext
  · simp [SeparableBaseChange.baseChangeMap, geometricSourceMap]
  · simp only [Category.assoc, SeparableBaseChange.baseChangeMap,
      pullback.map_snd,
      geometricSourceMap, pullback.lift_snd_assoc]
    exact congrArg (fun z => az ≫ z) sq.w

/-- The scalar-extension incidence square is cartesian over any field extension. -/
theorem geometricSourceMap_isPullback :
    IsPullback hI (geometricSourceMap k K f fI i v sq t) ih h := by
  refine IsPullback.of_bot ?_ (geometricSourceMap_square k K f fI i v sq t)
    (SeparableBaseChange.isPullback_baseChangeMap t f e)
  rw [SeparableBaseChange.baseChangeMap_snd t i e]
  have hv : geometricSourceMap k K f fI i v sq t ≫ ax = az ≫ v := pullback.lift_snd _ _ _
  rw [hv]
  exact (SeparableBaseChange.isPullback_baseChangeMap (i ≫ t) fI e).paste_vert sq

/-- Applied after `localIncidenceExchange` at the generic point,
this gives the base change map of the hyperplane inclusion over a separable
closure of the function field. -/
theorem separableIncidenceExchange [Algebra.IsSeparable k K] [QuasiCompact f] [QuasiSeparated f]
    (F : Sheaf X.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (univ : IsIso ((higherBaseChangeMapAb i f fI v sq.w q).app F)) :
    IsIso ((higherBaseChangeMapAb ih h hI (geometricSourceMap k K f fI i v sq t)
      (geometricSourceMap_square k K f fI i v sq t) q).app ((smallEtalePullbackAb ax).obj F)) := by
  let : QuasiCompact fI := MorphismProperty.of_isPullback sq.flip inferInstance
  let : QuasiSeparated fI := MorphismProperty.of_isPullback sq.flip inferInstance
  exact fiberExchange f fI h hI i v sq.w ih _ (geometricSourceMap_square k K f fI i v sq t)
    _ _ (SeparableBaseChange.isPullback_baseChangeMap t f e).w _ _
    (SeparableBaseChange.isPullback_baseChangeMap (i ≫ t) fI e).w
    (SeparableBaseChange.isPullback_baseChangeMap t i e).w.symm
    (pullback.lift_snd _ _ _).symm F q univ
    (SeparableBaseChange.isIso_higherBaseChangeMapAb k K t f _ _)
    (SeparableBaseChange.isIso_higherBaseChangeMapAb k K (i ≫ t) fI _ _)

private theorem purelyInseparableExchange [IsPurelyInseparable k K] (G : Sheaf X.smallEtaleTopology Ab.{u+1})
    (q : ℕ) : IsIso ((higherBaseChangeMapAb (pullback.snd e t) f h ax
      (SeparableBaseChange.isPullback_baseChangeMap t f e).w q).app G) := by
  have rad {A : Scheme.{u}} (r : A ⟶ Spec (.of k)) : UniversalHomeomorphism (pullback.snd e r) :=
    MorphismProperty.of_isPullback (P := @UniversalHomeomorphism) (IsPullback.of_hasPullback e r)
      (universalHomeomorphism_specMap_algebraMap k K)
  have : UniversalHomeomorphism (pullback.snd e t) := rad t
  have : UniversalHomeomorphism ax := rad (f ≫ t)
  have := isIso_smallEtaleDerivedBaseChangeAb_of_universalHomeomorphism
    (pullback.snd e t) f h ax (SeparableBaseChange.isPullback_baseChangeMap t f e).w
  rw [isIso_higherBaseChangeMapAb_app_iff]
  infer_instance

/-- Passage from a separable closure of the parameter field to its algebraic
closure preserves the inclusion exchange. More generally any purely
inseparable field extension has this property. -/
theorem purelyInseparableIncidenceExchange [IsPurelyInseparable k K]
    (F : Sheaf X.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (univ : IsIso ((higherBaseChangeMapAb i f fI v sq.w q).app F)) :
    IsIso ((higherBaseChangeMapAb ih h hI (geometricSourceMap k K f fI i v sq t)
      (geometricSourceMap_square k K f fI i v sq t) q).app ((smallEtalePullbackAb ax).obj F)) :=
  fiberExchange f fI h hI i v sq.w ih _ (geometricSourceMap_square k K f fI i v sq t)
    _ _ (SeparableBaseChange.isPullback_baseChangeMap t f e).w _ _
    (SeparableBaseChange.isPullback_baseChangeMap (i ≫ t) fI e).w
    (SeparableBaseChange.isPullback_baseChangeMap t i e).w.symm
    (pullback.lift_snd _ _ _).symm F q univ
    (purelyInseparableExchange k K f t _ _) (purelyInseparableExchange k K fI (i ≫ t) _ _)

end Geometric

section GenericHyperplane

variable {P I X Z D : Scheme.{u}} (f : X ⟶ P) (fI : Z ⟶ I) (i : I ⟶ P) (v : Z ⟶ X)
  (sq : IsPullback fI v i f) (t : P ⟶ D) [IsAffine D] [IsIntegral D]
  [QuasiCompact f] [QuasiSeparated f] (K : Type u)
  [Field K] [Algebra D.functionField K] [Algebra.IsSeparable D.functionField K]
local notation "η" => genericPoint D
local notation "π" => pullback.snd t (D.fromSpecStalk η)
local notation "e" => Spec.map (CommRingCat.ofHom (algebraMap D.functionField K))
local notation "F₁" => localRestriction f t η
local notation "F₂" => localRestriction fI (i ≫ t) η
local notation "I₁" => localRestriction i t η
local notation "V₁" => localSourceMap f fI i v sq t η
local notation "cart" => localSourceMap_isPullback f fI i v sq t η
local notation "V₂" => geometricSourceMap D.functionField K F₁ F₂ I₁ V₁ cart π
local notation "w₂" => geometricSourceMap_square D.functionField K F₁ F₂ I₁ V₁ cart π

/-- The inclusion exchange for the geometric generic member of the universal
family. Both its coefficient sheaf and the canonical comparison map are
transported through the parameter function field and its separable extension. -/
theorem geometricGenericIncidenceExchange (F : Sheaf X.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (univ : IsIso ((higherBaseChangeMapAb i f fI v sq.w q).app F)) :
    IsIso ((higherBaseChangeMapAb (SeparableBaseChange.baseChangeMap π I₁ e)
      (SeparableBaseChange.baseChangeMap π F₁ e) (SeparableBaseChange.baseChangeMap (I₁ ≫ π) F₂ e)
      V₂ w₂ q).app ((smallEtalePullbackAb (pullback.snd e (F₁ ≫ π))).obj
        ((smallEtalePullbackAb (pullback.fst (f ≫ t) (D.fromSpecStalk η))).obj F))) := by
  let : QuasiCompact F₁ := MorphismProperty.of_isPullback (localRestriction_isPullback f t η).flip inferInstance
  let : QuasiSeparated F₁ := MorphismProperty.of_isPullback (localRestriction_isPullback f t η).flip inferInstance
  exact separableIncidenceExchange D.functionField K F₁ F₂ I₁ V₁ cart π _ q
    (localIncidenceExchange f fI i v sq t η F q univ)

end GenericHyperplane
end DimensionGrowth.BettiIncidenceBaseChange
