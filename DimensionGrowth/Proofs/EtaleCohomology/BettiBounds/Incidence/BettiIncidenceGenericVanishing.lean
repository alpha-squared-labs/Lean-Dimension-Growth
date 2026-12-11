/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeGeneric
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeLocalization

/-! Ordinary higher direct image on any cartesian model of the geometric
generic parameter fibre, including the spatial open in a compactification. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace DimensionGrowth.BettiIncidenceBaseChange

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Ordinary base change at a parameter is independent of the two
cartesian schemes used to realize the fibre. -/
theorem higherExchange_cartesianFiber {Y P D B P₁ P₂ V₁ V₂ : Scheme.{u}}
    (f : Y ⟶ P) (t : P ⟶ D) (g : B ⟶ D)
    {p₁ : P₁ ⟶ P} {q₁ : P₁ ⟶ B} (base₁ : IsPullback p₁ q₁ t g)
    {p₂ : P₂ ⟶ P} {q₂ : P₂ ⟶ B} (base₂ : IsPullback p₂ q₂ t g)
    {h₁ : V₁ ⟶ P₁} {a₁ : V₁ ⟶ Y} (top₁ : IsPullback h₁ a₁ p₁ f)
    {h₂ : V₂ ⟶ P₂} {a₂ : V₂ ⟶ Y} (top₂ : IsPullback h₂ a₂ p₂ f)
    (F : Sheaf Y.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (okay : IsIso ((higherBaseChangeMapAb p₁ f h₁ a₁ top₁.w q).app F)) :
    IsIso ((higherBaseChangeMapAb p₂ f h₂ a₂ top₂.w q).app F) := by
  let A := base₂.isoIsPullback _ _ base₁
  let w₁ := (top₁.paste_horiz base₁.flip).flip
  let w₂ := (top₂.paste_horiz base₂.flip).flip
  let V := w₂.isoIsPullback _ _ w₁
  have ha : A.hom ≫ p₁ = p₂ := base₂.isoIsPullback_hom_fst _ _ base₁
  have hb : A.hom ≫ q₁ = q₂ := base₂.isoIsPullback_hom_snd _ _ base₁
  have va : V.hom ≫ a₁ = a₂ := w₂.isoIsPullback_hom_fst _ _ w₁
  have vb : V.hom ≫ h₁ ≫ q₁ = h₂ ≫ q₂ := w₂.isoIsPullback_hom_snd _ _ w₁
  have comm : h₂ ≫ A.hom = V.hom ≫ h₁ := by
    apply base₁.hom_ext
    · rw [Category.assoc, ha, Category.assoc, top₁.w, ← Category.assoc, va, top₂.w]
    · rw [Category.assoc, hb, Category.assoc, vb]
  have corners : IsPullback h₂ V.hom A.hom h₁ := IsPullback.of_vert_isIso ⟨comm⟩
  have hi := isIso_higherBaseChangeMapAb_app_of_isOpenImmersion corners q ((smallEtalePullbackAb a₁).obj F)
  have total := isIso_higherBaseChangeMapAb_app_of_paste f h₁ h₂ p₁ A.hom a₁ V.hom top₁.w comm q F okay hi
  exact (isIso_higherBaseChangeMapAb_app_congr f h₂ ha va _ top₂.w q F).1 total

section Generic

variable {Y P D : Scheme.{u}} (f : Y ⟶ P) (t : P ⟶ D)
  [IsAffine D] [IsIntegral D] [QuasiCompact f] [QuasiSeparated f]
  (K : Type u) [Field K] [Algebra D.functionField K] [Algebra.IsSeparable D.functionField K]
local notation "η" => genericPoint D
local notation "st" => D.fromSpecStalk η
local notation "e" => Spec.map (CommRingCat.ofHom (algebraMap D.functionField K))
local notation "π" => pullback.snd t st
local notation "F₁" => localRestriction f t η
local notation "r" => SeparableBaseChange.baseChangeMap π F₁ e
local notation "gP" => pullback.snd e π ≫ pullback.fst t st
local notation "gY" => pullback.snd e (F₁ ≫ π) ≫ pullback.fst (f ≫ t) st

/-- The parameter morphism for a separable geometric generic fibre. -/
abbrev genericParameterMap (D : Scheme.{u}) [IsIntegral D]
    (K : Type u) [Field K] [Algebra D.functionField K] : Spec (.of K) ⟶ D :=
  Spec.map (CommRingCat.ofHom (algebraMap D.functionField K)) ≫ D.fromSpecStalk (genericPoint D)

/-- All qcqs spatial opens and their hyperplane complements have ordinary
base change over this same parameter map. Both input squares may be arbitrary
chosen pullback models. -/
theorem geometricGenericExchange_onCartesian {P' V' : Scheme.{u}}
    {p : P' ⟶ P} {s : P' ⟶ Spec (.of K)} (base : IsPullback p s t (genericParameterMap D K))
    {h : V' ⟶ P'} {a : V' ⟶ Y} (top : IsPullback h a p f)
    (F : Sheaf Y.smallEtaleTopology Ab.{u+1}) (q : ℕ) :
    IsIso ((higherBaseChangeMapAb p f h a top.w q).app F) := by
  have base₁ : IsPullback (gP) (pullback.fst e π) t (genericParameterMap D K) :=
    (IsPullback.of_hasPullback e π).flip.paste_horiz (IsPullback.of_hasPullback t st)
  have top₁ : IsPullback r (gY) (gP) f :=
    (SeparableBaseChange.isPullback_baseChangeMap π F₁ e).paste_vert (localRestriction_isPullback f t η)
  exact higherExchange_cartesianFiber f t _ base₁ base top₁ top F q (geometricGenericExchange f t K F q)

end Generic
end DimensionGrowth.BettiIncidenceBaseChange
