/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionSpecialization
public import StacksFrontier.AlgebraicGeometry.ProjNoetherian.Basic

/-! The reverse exchange for the original projective geometric generic
hyperplane, assembled from its finitely many punctured affine lines. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial
open Stacks.ProjectiveCohomology Stacks.EtaleCohomology
open TopologicalSpace

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] (n : ℕ)
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "B" => Spec (.of T)
local notation "P" => AlgebraicGeometry.Proj (polyGrading T (n+1))
local notation "S" => AlgebraicGeometry.Proj (polyGrading k (n+1))
local notation "f" => (incidenceComplement (projectiveIncidence (X : Fin (n+1) → T))).ι
local notation "p" => projModelMap (n+1) (C : k →+* T)
local notation "t" => projModelToSpec T (n+1)
local notation "A" j:arg => pivotCoefficientBase k n j
local notation "r" j:arg => Spec.algebraMap (A j) (Polynomial (A j))
local notation "h" j:arg => Spec.algebraMap (Polynomial (A j)) (Localization.Away
  (Polynomial.X - Polynomial.C (projectiveChartSolvedCoefficient k j)))

/-- The punctured-line vanishing needed on the nonleading standard opens.
The affine coefficients are arbitrary abelian sheaves killed by `m`. -/
def ProjectivePivotExcisionAt (m : ℕ) : Prop :=
  ∀ (j : Fin (n+1)) {D : Scheme} (a : D ⟶ Spec (.of (Polynomial (A j))))
    (G : Sheaf (Spec (.of (A j))).smallEtaleTopology Ab.{1}),
    m • 𝟙 G = 0 → IsZero ((smallEtalePullbackAb (a ≫ r j)).obj G) → ∀ q : ℕ,
      IsZero ((smallEtalePullbackAb a).obj (((smallEtalePushforwardAb (h j)).rightDerived q).obj
        ((smallEtalePullbackAb (h j ≫ r j)).obj G)))

/-- Finite annihilation is inherited on each actual pivot. -/
theorem projectiveOpenImage_boundaryZero_of_pivots (m : ℕ) (pivots : ProjectivePivotExcisionAt k n m)
    {D : Scheme} (d : D ⟶ P) (F : Sheaf (S).smallEtaleTopology Ab.{1}) (ann : m • 𝟙 F = 0)
    (q : ℕ) (hz : IsZero ((smallEtalePullbackAb (d ≫ p)).obj F)) :
    IsZero ((smallEtalePullbackAb d).obj (((smallEtalePushforwardAb (f)).rightDerived q).obj
      ((smallEtalePullbackAb ((f) ≫ p)).obj F))) := by
  apply projectiveOpenImage_boundaryZero k n d F q hz
  intro j
  let W := smallEtalePullbackAb (pivotSpatialProjection k n j)
  exact fun z => pivots j _ (W.obj F) (by rw [← W.map_id, ← W.map_nsmul, ann, W.map_zero]) z q

/-- The open immersion of the original hyperplane complement is quasi-compact
over the Noetherian parameter ring. -/
theorem projectiveComplement_quasiCompact : QuasiCompact (f) := by
  have : NoetherianSpace (P) := inferInstance
  let V := incidenceComplement (projectiveIncidence (X : Fin (n+1) → T))
  have : NoetherianSpace V.toScheme := inferInstanceAs (NoetherianSpace V)
  infer_instance

variable (K : Type) [Field K] [Algebra (Spec (.of (MvPolynomial (Fin (n+1)) k))).functionField K]
  [Algebra.IsSeparable (Spec (.of (MvPolynomial (Fin (n+1)) k))).functionField K]
local notation "η" => genericPoint (B)
local notation "st" => (B).fromSpecStalk η
local notation "π" => pullback.snd (t) st
local notation "F₁" => localRestriction (f) (t) η
local notation "e" => Spec.map (CommRingCat.ofHom (algebraMap (B).functionField K))
local notation "fK" => SeparableBaseChange.baseChangeMap π F₁ e
local notation "γ" => pullback.snd e π ≫ pullback.fst (t) st
local notation "ν" => pullback.snd e (F₁ ≫ π) ≫ pullback.fst ((f) ≫ t) st

/-- On the geometric generic hyperplane complement the spatial extension
by zero of the actual restricted direct image equals the actual direct
image of the spatial extension by zero. -/
def projectiveGenericReverseExchangeIso_of_pivots (m : ℕ) (pivots : ProjectivePivotExcisionAt k n m)
    {U Z : Scheme} (j : U ⟶ S) [IsOpenImmersion j] (i : Z ⟶ S) [IsClosedImmersion i]
    (ranges : Set.range j.base = (Set.range i.base)ᶜ) (L : Sheaf U.smallEtaleTopology Ab.{1})
    (ann : m • 𝟙 L = 0) :=
  letI : QuasiCompact (f) := projectiveComplement_quasiCompact k n
  spatialReverseExchange_onFiber j i ranges (p) (f) (γ) fK (ν)
    (smallEtaleRectangle_comm (f) F₁ fK (pullback.fst (t) st) (pullback.snd e π)
      (pullback.fst ((f) ≫ t) st) (pullback.snd e (F₁ ≫ π)) (localRestriction_fst (f) (t) η)
      (SeparableBaseChange.isPullback_baseChangeMap π F₁ e).w) L
    (fun q => geometricGenericExchange (f) (t) K _ q)
    (fun q hz => projectiveOpenImage_boundaryZero_of_pivots k n m pivots _ _ (by
      rw [← (extensionByZero.{0,0} j).map_id, ← (extensionByZero.{0,0} j).map_nsmul, ann, Functor.map_zero]) q hz)

end DimensionGrowth.BettiIncidenceBaseChange
