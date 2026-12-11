/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyCharts
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseFibre

/-! The marked affine chart over the parameter ring is a principal open.
Its formation and its hyperplane section commute with arbitrary parameter
specialization, including specialization to a closed point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.BettiIncidenceBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 25000
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A) (y : B) (h : φ x = y)
local notation "loc" t:arg => Localization.Away t
local notation "spec" t:arg => Spec.map (CommRingCat.ofHom t)

def principalChartMap : loc x →+* loc y :=
  IsLocalization.Away.lift x (g := (algebraMap B (loc y)).comp φ) (by
    change IsUnit (algebraMap B (loc y) (φ x))
    rw [h]
    exact IsLocalization.Away.algebraMap_isUnit (S:=loc y) y)

@[simp] theorem principalChartMap_apply (t : A) :
    principalChartMap φ x y h (algebraMap A (loc x) t) = algebraMap B (loc y) (φ t) :=
  IsLocalization.Away.lift_eq _ _ _

theorem principalChartMap_isPullback :
    IsPullback (spec (principalChartMap φ x y h)) (Spec.algebraMap B (loc y))
      (Spec.algebraMap A (loc x)) (spec φ) := by
  have : IsLocalization ((Submonoid.powers x).map φ) (loc y) := by
    rw [Submonoid.map_powers,h]; infer_instance
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization φ
    (principalChartMap φ x y h) (RingHom.ext (principalChartMap_apply φ x y h)) (Submonoid.powers x))).flip

variable (R : Type) [CommRing R] {d : ℕ} (v : Fin d)
local notation "P" R:arg n:arg => MvPolynomial (Fin n) R
abbrev markedChartRing := Localization.Away (X v : P R d)
abbrev markedChartOpen := Spec.algebraMap (P R d) (markedChartRing R v)
abbrev markedChartStructure := markedChartOpen R v ≫ Spec.algebraMap R (P R d)

instance markedChart_isOpen : IsOpenImmersion (markedChartOpen R v) := IsOpenImmersion.of_isLocalization (X v)
theorem markedChart_smooth : SmoothOfRelativeDimension d (markedChartStructure R v) := by
  have : SmoothOfRelativeDimension d (Spec.algebraMap R (P R d)) := smoothOfRelativeDimension_specMap_C R d
  exact SmoothOfRelativeDimension.etale_comp d _ _

variable {R} {S : Type} [CommRing S] (f : R →+* S)
def markedChartBaseChange : markedChartRing R v →+* markedChartRing S v :=
  principalChartMap (MvPolynomial.map f) (X v) (X v) (MvPolynomial.map_X f v)

theorem markedChartBaseChange_isPullback :
    IsPullback (spec (markedChartBaseChange v f)) (markedChartStructure S v) (markedChartStructure R v) (spec f) := by
  let top := principalChartMap_isPullback (MvPolynomial.map f) (X v) (X v) (MvPolynomial.map_X f v)
  exact top.paste_vert (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map f (Fin d))).flip

variable (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j}) (e : Fin (d+1) ≃ Option (Fin d))
variable (u : Fin (d+1) → R) (w : Fin d) (v₁ : Fin (d+1)) (hv : e v₁ = some w)
include hv in
theorem markedChart_coordinate : sectionAffineMap j a e u (X v₁) = X w := by simp [sectionAffineMap,hv]

def markedChartSection : markedChartRing R v₁ →+* markedChartRing R w :=
  principalChartMap (sectionAffineMap j a e u).toRingHom (X v₁) (X w) (markedChart_coordinate j a e u w v₁ hv)

theorem markedChartSection_isPullback :
    IsPullback (spec (markedChartSection j a e u w v₁ hv)) (markedChartOpen R w)
      (markedChartOpen R v₁) (spec (sectionAffineMap j a e u).toRingHom) :=
  principalChartMap_isPullback (sectionAffineMap j a e u).toRingHom (X v₁) (X w) (markedChart_coordinate j a e u w v₁ hv)

instance markedChartSection_closed : IsClosedImmersion (spec (markedChartSection j a e u w v₁ hv)) :=
  MorphismProperty.of_isPullback (markedChartSection_isPullback j a e u w v₁ hv).flip (sectionAffine_closed j a e u)

theorem markedChartSection_structure :
    spec (markedChartSection j a e u w v₁ hv) ≫ markedChartStructure R v₁ = markedChartStructure R w := by
  rw [markedChartStructure, ← Category.assoc, (markedChartSection_isPullback j a e u w v₁ hv).w, Category.assoc,
    sectionAffine_structure]

end DimensionGrowth.BettiIncidenceBaseChange
