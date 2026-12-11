/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilMarkedPlaneBlowup

/-! Affine charts throughout the specified global Euclidean modification
of the coordinate plane, with their maps to the original plane. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R]
local notation "P₂" => Spec (CommRingCat.of (Poly R 2))
local notation "End₂" => Poly R 2 →ₐ[R] Poly R 2
abbrev planeMap (v : End₂) := Spec.map (CommRingCat.ofHom v.toRingHom)

inductive EuclideanPath : (d q : ℕ) → End₂ → Prop where
  | terminal (d q : ℕ) (stop : d = 0 ∨ q = 0) : EuclideanPath d q (AlgHom.id R _)
  | leftLeaf (d q : ℕ) (le : d ≤ q) : EuclideanPath d q (boundaryBlowupFirst R)
  | rightLeaf (d q : ℕ) (le : q ≤ d) : EuclideanPath d q (boundaryBlowupSecond R)
  | leftChild (d q : ℕ) (le : q ≤ d) {v : End₂} (next : EuclideanPath (d-q) q v) :
      EuclideanPath d q (v.comp (boundaryBlowupFirst R))
  | rightChild (d q : ℕ) (le : d ≤ q) {v : End₂} (next : EuclideanPath d (q-d) v) :
      EuclideanPath d q (v.comp (boundaryBlowupSecond R))

abbrev planeModification (d q : ℕ) :=
  euclideanBoundaryModification (P₂) (coordinateAxisMark R 0) (coordinateAxisMark R 1) d q

def hasPlaneChart {X : Scheme.{0}} (p : X ⟶ P₂) (y : X) (v : End₂) : Prop :=
  ∃ u : P₂ ⟶ X, IsOpenImmersion u ∧ y ∈ Set.range u ∧ u ≫ p = planeMap R v

private theorem isoOverEmptyCentre {X : Scheme.{0}} (D H : X.IdealSheafData) (d q : ℕ)
    (empty : D ⊔ H = ⊤) : IsIso (euclideanBoundaryModification X D H d q).hom := by
  let p := (euclideanBoundaryModification X D H d q).hom
  let U : X.Opens := ⊤
  have : IsIso (p ∣_ U) := euclideanBoundaryModification_iso X D H d q U (by simp [empty])
  have : IsIso U.ι := inferInstanceAs (IsIso X.topIso.hom)
  have : IsIso (p ⁻¹ᵁ U).ι := by
    rw [show p ⁻¹ᵁ U = ⊤ from rfl]
    exact inferInstanceAs (IsIso (euclideanBoundaryModification X D H d q).left.topIso.hom)
  have : IsIso ((p ⁻¹ᵁ U).ι ≫ p) := by rw [← morphismRestrict_ι]; infer_instance
  exact IsIso.of_isIso_comp_left (p ⁻¹ᵁ U).ι p

private theorem pullbackPoint {X' Y' X Y : Scheme.{0}} {p' : X' ⟶ Y'} {h : X' ⟶ X}
    {u : Y' ⟶ Y} {p : X ⟶ Y} [IsOpenImmersion u] (sq : IsPullback p' h u p)
    (y : X) (mem : p y ∈ Set.range u) : ∃ z : X', h z = y := by
  obtain ⟨w,hw⟩ := (IsOpenImmersion.range_pullbackSnd u p).ge mem
  refine ⟨sq.isoPullback.inv w,?_⟩
  change (sq.isoPullback.inv ≫ h) w = y
  rwa [sq.isoPullback_inv_snd]

private theorem liftChart {X Y Z : Scheme.{0}} {p' : X ⟶ P₂} {h : X ⟶ Y}
    {u : P₂ ⟶ Z} {p : Y ⟶ Z} {r : Z ⟶ P₂} [IsOpenImmersion h]
    (sq : IsPullback p' h u p) {y : Y} {z : X} (hz : h z = y)
    {v w : End₂} (cu : u ≫ r = planeMap R w) (c : hasPlaneChart R p' z v) :
    hasPlaneChart R (p ≫ r) y (v.comp w) := by
  obtain ⟨c,op,⟨t,ht⟩,over⟩ := c
  refine ⟨c ≫ h,inferInstance,⟨t,?_⟩,?_⟩
  · change h (c t) = y
    rwa [ht]
  · rw [Category.assoc,← Category.assoc h,← sq.w,Category.assoc p',cu,← Category.assoc,over]
    exact (Spec.map_comp _ _).symm

private theorem selfChart {X : Scheme.{0}} (p : X ⟶ P₂) [IsIso p] (z : X) :
    hasPlaneChart R p z (AlgHom.id R _) := by
  refine ⟨inv p,inferInstance,⟨p z,?_⟩,?_⟩
  · exact congrArg (fun m : X ⟶ X ↦ m z) (IsIso.hom_inv_id p)
  · rw [IsIso.inv_hom_id]; exact (Spec.map_id _).symm

local notation "C₂" => markedPlaneCentre R
local notation "B₂" => Stacks.Blowup.blowUp (C₂)
local notation "p₂" => Stacks.Blowup.blowUpToBase (C₂)

private instance [IsNoetherianRing R] : IsNoetherian (B₂) where
  toCompactSpace := @QuasiCompact.compactSpace_of_compactSpace _ _ (p₂) inferInstance inferInstance
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (p₂)

private theorem gluePlaneStep [IsNoetherianRing R] (D H : (B₂).IdealSheafData) (a b d q : ℕ)
    (next : ∀ (i : Fin 2) (u : P₂ ⟶ B₂) [IsOpenImmersion u],
      u ≫ (p₂) = planeMap R (planeSubstitution R i) →
      let M := euclideanBoundaryModification (P₂) (D.comap u) (H.comap u) a b
      ∀ z : M.left, ∃ v : End₂, EuclideanPath R d q (v.comp (planeSubstitution R i)) ∧ hasPlaneChart R M.hom z v) :
    let M := euclideanBoundaryModification (B₂) D H a b
    ∀ y : M.left, ∃ v : End₂, EuclideanPath R d q v ∧ hasPlaneChart R (M.hom ≫ (p₂)) y v := by
  intro M y
  obtain ⟨u,op,cover,over⟩ := markedPlaneAtlas R
  obtain ⟨i,w,hw⟩ := cover (M.hom y)
  obtain ⟨h,sq⟩ := euclideanBoundaryModification_flat (u i) D H a b
  have : IsOpenImmersion h := MorphismProperty.of_isPullback sq (op i)
  obtain ⟨z,hz⟩ := pullbackPoint sq y ⟨w,hw⟩
  obtain ⟨v,path,chart⟩ := next i (u i) (over i) z
  exact ⟨_,path,liftChart R sq hz (over i) chart⟩

private theorem missingMark (i : Fin 2) :
    affineBoundaryIdeal (Ideal.span {residualMark R i i}) = ⊤ := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [affineBoundaryIdeal_top]
  change (Ideal.span {residualMark R i i}).map _ = ⊤
  rw [residualMark,ite_eq_left rfl,Ideal.span_singleton_one,Ideal.map_top]

/-- For every point of the globally specified modification there is an
open chart from the coordinate plane. Its composite with the map all
the way to the original plane is exactly the recorded Euclidean path. -/
theorem euclideanPlaneAtlas [IsDomain R] [IsNoetherianRing R] (d q : ℕ) :
    ∀ y : (planeModification R d q).left, ∃ v : End₂, EuclideanPath R d q v ∧
      hasPlaneChart R (planeModification R d q).hom y v := by
  unfold planeModification
  rw [euclideanBoundaryModification.eq_1]
  by_cases stop : d = 0 ∨ q = 0
  · rw [dite_eq_left stop]
    exact fun y ↦ ⟨_,.terminal d q stop,selfChart R (𝟙 _) y⟩
  rw [dite_eq_right stop]
  by_cases le : d ≤ q
  · rw [dite_eq_left le]
    apply gluePlaneStep R _ _ d (q-d)
    intro i u _ over
    obtain ⟨exc,strict⟩ := markedPlaneChartIdeals R i u over
    rw [exc,strict]
    fin_cases i
    · intro M z
      have : IsIso M.hom := isoOverEmptyCentre _ _ _ _ (top_unique ((missingMark R 0).ge.trans le_sup_left))
      exact ⟨_,.leftLeaf d q le,selfChart R M.hom z⟩
    · change ∀ z : (planeModification R d (q-d)).left, ∃ v : End₂,
        EuclideanPath R d q (v.comp (boundaryBlowupSecond R)) ∧ hasPlaneChart R _ z v
      intro z
      obtain ⟨v,path,chart⟩ := euclideanPlaneAtlas d (q-d) z
      exact ⟨_,.rightChild d q le path,chart⟩
  · rw [dite_eq_right le]
    apply gluePlaneStep R _ _ (d-q) q
    intro i u _ over
    obtain ⟨exc,strict⟩ := markedPlaneChartIdeals R i u over
    rw [exc,strict]
    fin_cases i
    · change ∀ z : (planeModification R (d-q) q).left, ∃ v : End₂,
        EuclideanPath R d q (v.comp (boundaryBlowupFirst R)) ∧ hasPlaneChart R _ z v
      intro z
      obtain ⟨v,path,chart⟩ := euclideanPlaneAtlas (d-q) q z
      exact ⟨_,.leftChild d q (by omega) path,chart⟩
    · intro M z
      have : IsIso M.hom := isoOverEmptyCentre _ _ _ _ (top_unique ((missingMark R 1).ge.trans le_sup_right))
      exact ⟨_,.rightLeaf d q (by omega),selfChart R M.hom z⟩
termination_by d+q
decreasing_by all_goals omega

end DimensionGrowth.WeilDeformation
