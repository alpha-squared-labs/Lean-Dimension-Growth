/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeFiber
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.Basic

/-! A single genuine geometric point of the parameter space computes all
ordinary direct image fibres. The algebraic extension is split into its
separable part and a purely inseparable extension. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace DimensionGrowth.BettiIncidenceBaseChange

universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def actualGenericParameterPoint (D : Scheme.{u}) [IsIntegral D]
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra D.functionField K] : GeometricPoint D where
  residueField := K
  hom := genericParameterMap D K

theorem actualGenericParameterPoint_liesOver (D : Scheme.{u}) [IsIntegral D]
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra D.functionField K] :
    (actualGenericParameterPoint D K).LiesOver (genericPoint D) := by
  change D.fromSpecStalk (genericPoint D) _ = genericPoint D
  convert D.fromSpecStalk_closedPoint (x := genericPoint D) using 2
  exact Subsingleton.elim _ _

variable {Y P D : Scheme.{u}} (f : Y ⟶ P) (t : P ⟶ D)
  [IsAffine D] [IsIntegral D] [QuasiCompact f] [QuasiSeparated f]
  (K : Type u) [Field K] [Algebra D.functionField K] [Algebra.IsAlgebraic D.functionField K]
local notation "kₛ" => ↥(separableClosure D.functionField K)
local notation "s" => genericParameterMap D kₛ
local notation "e" => Spec.map (CommRingCat.ofHom (algebraMap kₛ K))
local notation "p" => pullback.fst t s
local notation "π" => pullback.snd t s
local notation "h" => pullback.fst (p) f
local notation "a" => pullback.snd (p) f
local notation "r" => SeparableBaseChange.baseChangeMap π (h) e
local notation "gp" => pullback.snd e π
local notation "ga" => pullback.snd e ((h) ≫ π)

/-- Ordinary direct image on a qcqs open complement after passage to any
algebraic extension of the function field, hence to an actual algebraically
closed geometric point also in positive characteristic. -/
theorem algebraicGenericExchange_onCartesian {P' V' : Scheme.{u}}
    {d : P' ⟶ P} {b : P' ⟶ Spec (.of K)} (base : IsPullback d b t (genericParameterMap D K))
    {r' : V' ⟶ P'} {a' : V' ⟶ Y} (top : IsPullback r' a' d f)
    (F : Sheaf Y.smallEtaleTopology Ab.{u+1}) (q : ℕ) :
    IsIso ((higherBaseChangeMapAb d f r' a' top.w q).app F) := by
  let : IsPurelyInseparable kₛ K := separableClosure.isPurelyInseparable D.functionField K
  have comp : (e) ≫ (s) = genericParameterMap D K := by
    unfold genericParameterMap
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
  have bs := IsPullback.of_hasPullback t (s)
  have hs := IsPullback.of_hasPullback (p) f
  have bp : IsPullback (gp ≫ p) (pullback.fst e π) t (genericParameterMap D K) :=
    comp ▸ (IsPullback.of_hasPullback e π).flip.paste_horiz bs
  have top₀ := SeparableBaseChange.isPullback_baseChangeMap π (h) e
  have top₁ := top₀.paste_vert hs
  have rad {U : Scheme.{u}} (u₀ : U ⟶ Spec (.of kₛ)) : UniversalHomeomorphism (pullback.snd e u₀) :=
    MorphismProperty.of_isPullback (P := @UniversalHomeomorphism) (IsPullback.of_hasPullback e u₀)
      (universalHomeomorphism_specMap_algebraMap kₛ K)
  have : UniversalHomeomorphism (gp) := rad π
  have : UniversalHomeomorphism (ga) := rad ((h) ≫ π)
  have := isIso_smallEtaleDerivedBaseChangeAb_of_universalHomeomorphism (gp) (h) r (ga) top₀.w
  have pure : IsIso ((higherBaseChangeMapAb (gp) (h) r (ga) top₀.w q).app ((smallEtalePullbackAb (a)).obj F)) := by
    rw [isIso_higherBaseChangeMapAb_app_iff]
    infer_instance
  exact higherExchange_cartesianFiber f t _ bp base top₁ top F q
    (isIso_higherBaseChangeMapAb_app_of_paste f (h) r (p) (gp) (a) (ga) hs.w top₀.w q F
      (geometricGenericExchange_onCartesian f t kₛ bs hs F q) pure)

end DimensionGrowth.BettiIncidenceBaseChange
