/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcision
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeFiber

/-! Specialization of the spatial boundary of the direct image from the
hyperplane complement to the separable geometric generic fiber and through
any subsequent purely inseparable change of field. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace DimensionGrowth.BettiIncidenceBaseChange

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A boundary vanishing for the universal direct image persists after any
base change for which the higher direct image specializes isomorphically. -/
theorem spatialBoundaryZero_baseChange {P Y Z P' Y' Z' : Scheme.{u}}
    (f : Y ⟶ P) (i : Z ⟶ P) (g : P' ⟶ P) (h : Y' ⟶ P') (v : Y' ⟶ Y) (w : h ≫ g = v ≫ f)
    (i' : Z' ⟶ P') (z : Z' ⟶ Z) (wi : i' ≫ g = z ≫ i) (G : Sheaf Y.smallEtaleTopology Ab.{u+1})
    (q : ℕ) (exchange : IsIso ((higherBaseChangeMapAb g f h v w q).app G))
    (hz : IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb f).rightDerived q).obj G))) :
    IsZero ((smallEtalePullbackAb i').obj (((smallEtalePushforwardAb h).rightDerived q).obj ((smallEtalePullbackAb v).obj G))) :=
  (pullbackBoundaryZero i' z g i wi _ hz).of_iso ((smallEtalePullbackAb i').mapIso
    (asIso ((higherBaseChangeMapAb g f h v w q).app G)).symm)

section GenericPoint

variable {Y P D : Scheme.{u}} (f : Y ⟶ P) (t : P ⟶ D) [IsAffine D] [IsIntegral D]
  [QuasiCompact f] [QuasiSeparated f] (K : Type u) [Field K] [Algebra D.functionField K]
  [Algebra.IsSeparable D.functionField K]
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

/-- The boundary vanishes on the actual geometric generic fiber over a
separable extension of the parameter function field. All the degrees use
the same generic parameter. -/
theorem geometricGeneric_spatialBoundaryZero {Z : Scheme.{u}} (i : Z ⟶ P)
    (G : Sheaf Y.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (hz : IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb f).rightDerived q).obj G))) :
    IsZero ((smallEtalePullbackAb (pullback.snd i (sS ≫ pS))).obj
      (((smallEtalePushforwardAb r).rightDerived q).obj ((smallEtalePullbackAb (sT ≫ pT)).obj G))) :=
  spatialBoundaryZero_baseChange f i (sS ≫ pS) r (sT ≫ pT) _ _ _ pullback.condition.symm
    G q (geometricGenericExchange f t K G q) hz

end GenericPoint

section PurelyInseparable

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K]
  {P Y : Scheme.{u}} (f : Y ⟶ P) (t : P ⟶ Spec (.of k))
local notation "e" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "r" => SeparableBaseChange.baseChangeMap t f e
local notation "a" => pullback.snd e (f ≫ t)
local notation "p" => pullback.snd e t

/-- A purely inseparable extension after passage to the separable closure
preserves the vanishing. The two pullback maps are universal homeomorphisms. -/
theorem purelyInseparable_spatialBoundaryZero {Z : Scheme.{u}} (i : Z ⟶ P)
    (G : Sheaf Y.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (hz : IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb f).rightDerived q).obj G))) :
    IsZero ((smallEtalePullbackAb (pullback.snd i (p))).obj
      (((smallEtalePushforwardAb r).rightDerived q).obj ((smallEtalePullbackAb (a)).obj G))) := by
  have rad {U : Scheme.{u}} (c : U ⟶ Spec (.of k)) : UniversalHomeomorphism (pullback.snd e c) :=
    MorphismProperty.of_isPullback (P := @UniversalHomeomorphism) (IsPullback.of_hasPullback e c)
      (universalHomeomorphism_specMap_algebraMap k K)
  have : UniversalHomeomorphism (p) := rad t
  have : UniversalHomeomorphism (a) := rad (f ≫ t)
  have sq := SeparableBaseChange.isPullback_baseChangeMap t f e
  have := isIso_smallEtaleDerivedBaseChangeAb_of_universalHomeomorphism (p) f r (a) sq.w
  apply spatialBoundaryZero_baseChange f i (p) r (a) sq.w _ _ pullback.condition.symm G q _ hz
  rw [isIso_higherBaseChangeMapAb_app_iff]
  infer_instance

end PurelyInseparable
end DimensionGrowth.BettiIncidenceBaseChange
