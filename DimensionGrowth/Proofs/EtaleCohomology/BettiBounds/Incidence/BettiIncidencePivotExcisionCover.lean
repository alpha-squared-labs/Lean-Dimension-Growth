/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcision

/-! The ambient spatial boundary of the original open-complement direct
image is tested on every pivot, with its coefficient pulled back from the
original spatial projective scheme. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.DerivedFunctor MvPolynomial Stacks.ProjectiveCohomology

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

/-- Compatible paths into the spatial scheme induce canonically isomorphic
restrictions of its coefficient sheaf. -/
def restrictionAlongSquareIso {W U V S : Scheme.{u}} (a : W ⟶ U) (b : U ⟶ S)
    (c : W ⟶ V) (d : V ⟶ S) (w : a ≫ b = c ≫ d) (F : Sheaf S.smallEtaleTopology Ab.{u+1}) :
    (smallEtalePullbackAb a).obj ((smallEtalePullbackAb b).obj F) ≅
      (smallEtalePullbackAb c).obj ((smallEtalePullbackAb d).obj F) :=
  (smallEtalePullbackAbCompIso a b).app F ≪≫
    eqToIso (congrArg (fun m => (smallEtalePullbackAb m).obj F) w) ≪≫ ((smallEtalePullbackAbCompIso c d).app F).symm

/-- On a chart over an auxiliary base `A`, the original direct image is
locally tested using the spatial sheaf pulled back to `A`. -/
theorem spatialPivot_boundaryZero {W U P Y S A D : Scheme.{u}} (p : P ⟶ S)
    (b : Y ⟶ P) (t : D ⟶ P) (c : U ⟶ P) [IsOpenImmersion c] (h : W ⟶ U) (v : W ⟶ Y)
    (sq : IsPullback h v c b) (r : U ⟶ A) (s : A ⟶ S) (triangle : c ≫ p = r ≫ s)
    (F : Sheaf S.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (bound : IsZero ((smallEtalePullbackAb (t ≫ p)).obj F))
    (chart : IsZero ((smallEtalePullbackAb (pullback.fst c t ≫ r)).obj ((smallEtalePullbackAb s).obj F)) →
      IsZero ((smallEtalePullbackAb (pullback.fst c t)).obj (((smallEtalePushforwardAb h).rightDerived q).obj
        ((smallEtalePullbackAb (h ≫ r)).obj ((smallEtalePullbackAb s).obj F))))) :
    IsZero ((smallEtalePullbackAb (pullback.snd c t)).obj ((smallEtalePullbackAb t).obj
      (((smallEtalePushforwardAb b).rightDerived q).obj ((smallEtalePullbackAb (b ≫ p)).obj F)))) := by
  let l := pullback.fst c t
  let d := pullback.snd c t
  have outer : (l ≫ r) ≫ s = d ≫ t ≫ p := by
    rw [Category.assoc, ← triangle, ← Category.assoc, pullback.condition, Category.assoc]
  have inner : v ≫ b ≫ p = (h ≫ r) ≫ s := by rw [Category.assoc, ← triangle, sq.w_assoc]
  have loc := chart (pullbackBoundaryZero (l ≫ r) d s (t ≫ p) outer F bound)
  let e := restrictionAlongSquareIso v (b ≫ p) (h ≫ r) s inner F
  exact restrictOpenImage_boundaryZero b t c h v sq _ q
    (loc.of_iso ((smallEtalePullbackAb l).mapIso (((smallEtalePushforwardAb h).rightDerived q).mapIso e)))

/-- The open complement itself needs no transverse calculation. -/
theorem complementSelf_boundaryZero {V P S D : Scheme.{u}} (b : V ⟶ P) [IsOpenImmersion b]
    (p : P ⟶ S) (t : D ⟶ P) (F : Sheaf S.smallEtaleTopology Ab.{u+1})
    (hz : IsZero ((smallEtalePullbackAb (t ≫ p)).obj F)) (q : ℕ) :
    IsZero ((smallEtalePullbackAb (pullback.snd b t)).obj ((smallEtalePullbackAb t).obj
      (((smallEtalePushforwardAb b).rightDerived q).obj ((smallEtalePullbackAb (b ≫ p)).obj F)))) := by
  let l := pullback.fst b t
  let d := pullback.snd b t
  let F' := (smallEtalePullbackAb (b ≫ p)).obj F
  have localZero := openSelf_higherBoundaryZero b l F' (pullbackBoundaryZero l d (b ≫ p) (t ≫ p)
    (pullback.condition_assoc (h := p)) F hz) q
  exact localZero.of_iso (restrictionAlongSquareIso d t l b pullback.condition.symm _)

section Projective

variable (k : Type) [CommRing k] (n : ℕ)
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "P" => AlgebraicGeometry.Proj (polyGrading T (n+1))
local notation "P₀" => AlgebraicGeometry.Proj (polyGrading k (n+1))
local notation "b" => (incidenceComplement (projectiveIncidence (X : Fin (n+1) → T))).ι
local notation "p" => projModelMap (n+1) (C : k →+* T)

/-- Pivot-coordinate polynomial base; it includes all spatial coordinates
and all parameter coordinates except the intercept. -/
abbrev pivotCoefficientBase (j : Fin (n+1)) := MvPolynomial {i : Fin (n+1) // i ≠ j}
  (MvPolynomial (Option {i : Fin (n+1) // i ≠ j}) k)

def pivotSpatialProjection (j : Fin (n+1)) : Spec (.of (pivotCoefficientBase k n j)) ⟶ P₀ :=
  Spec.map (CommRingCat.ofHom (C : MvPolynomial (Option {i : Fin (n+1) // i ≠ j}) k →+* pivotCoefficientBase k n j)) ≫
    indexedChart j.succ (spatialChartIndex j) k

local notation "A" j:arg => pivotCoefficientBase k n j
local notation "r" j:arg => Spec.algebraMap (A j) (Polynomial (A j))
local notation "h" j:arg => Spec.algebraMap (Polynomial (A j)) (Localization.Away
  (Polynomial.X - Polynomial.C (projectiveChartSolvedCoefficient k j)))
local notation "a" j:arg => pivotAmbient k j

def pivotOrComplement : (j : Option (Fin (n+1))) → Scheme
  | none => (incidenceComplement (projectiveIncidence (X : Fin (n+1) → T))).toScheme
  | some j => Spec (.of (Polynomial (A j)))

def pivotOrComplementMap (j : Option (Fin (n+1))) : pivotOrComplement k n j ⟶ P :=
  match j with
  | none => b
  | some j => a j

theorem pivotOrComplementMap_cover : ⋃ j, Set.range (pivotOrComplementMap k n j).base = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have cover := projectiveIncidence_openComplement_pivots_cover (X : Fin (n+1) → T)
  rcases cover.ge (Set.mem_univ x) with hc | hp
  · exact Set.mem_iUnion.mpr ⟨none, ⟨⟨x,hc⟩,rfl⟩⟩
  · obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    exact Set.mem_iUnion.mpr ⟨some j, by change x ∈ (a j).opensRange; rw [pivotAmbient_opensRange]; exact hj⟩

/-- Descent on the actual projective universal family. The coefficient on
all pivot charts is the pullback of the same spatial sheaf. -/
theorem projectiveOpenImage_boundaryZero {D : Scheme} (t : D ⟶ P)
    (F : Sheaf (P₀).smallEtaleTopology Ab.{1}) (q : ℕ)
    (hz : IsZero ((smallEtalePullbackAb (t ≫ p)).obj F))
    (localZero : ∀ j : Fin (n+1),
      let l := pullback.fst (a j) t
      let G := (smallEtalePullbackAb (pivotSpatialProjection k n j)).obj F
      IsZero ((smallEtalePullbackAb (l ≫ r j)).obj G) →
        IsZero ((smallEtalePullbackAb l).obj (((smallEtalePushforwardAb (h j)).rightDerived q).obj
          ((smallEtalePullbackAb (h j ≫ r j)).obj G)))) :
    IsZero ((smallEtalePullbackAb t).obj (((smallEtalePushforwardAb (b)).rightDerived q).obj
      ((smallEtalePullbackAb (b ≫ p)).obj F))) := by
  apply boundaryZero_of_cover (fun j => pullback.snd (pivotOrComplementMap k n j) t)
    (boundaryPullbackCover t _ (pivotOrComplementMap_cover k n)) _
  intro j
  cases j with
  | none => exact complementSelf_boundaryZero (b) (p) t F hz q
  | some j =>
    exact spatialPivot_boundaryZero (p) (b) t (a j) (h j) (pivotOpenMap k j)
      (pivotOpen_isPullback k j).flip (r j) (pivotSpatialProjection k n j) (pivotAmbient_overSpatial k j) F q hz (localZero j)

end Projective
end DimensionGrowth.BettiIncidenceBaseChange
