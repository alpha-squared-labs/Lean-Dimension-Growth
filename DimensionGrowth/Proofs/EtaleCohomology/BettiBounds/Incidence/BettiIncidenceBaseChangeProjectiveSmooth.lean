/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjective
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjectiveCharts
public import StacksFrontier.AlgebraicGeometry.SegreChartProduct.Ring

/-! The universal hyperplane on the normalized dual chart is smooth over
spatial projective space. The affine coordinate isomorphisms belong to the
actual standard charts of its global closed immersion. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open MvPolynomial Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.SegreChartProduct (awayCongr awayCongr_mk)
open HomogeneousLocalization

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [CommRing k] {n : ℕ} (j : Fin (n+1))
local notation "J" => {i : Fin (n+1) // i ≠ j}
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "G" => homogeneousSubmodule (Fin (n+2)) k
local notation "H" => homogeneousSubmodule (Fin (n+1)) T

/-- The spatial chart coordinates consist of the zeroth one and the
nonpivot coordinates on the hyperplane chart. -/
def spatialChartIndex : Option J ≃ {a : Fin (n+2) // a ≠ j.succ} where
  toFun
    | none => ⟨0, (Fin.succ_ne_zero _).symm⟩
    | some i => ⟨i.val.succ, fun e => i.property (Fin.succ_injective _ e)⟩
  invFun a := Fin.cases (fun _ => none)
    (fun i h => some ⟨i, fun e => h (congrArg Fin.succ e)⟩) a.val a.property
  left_inv := by rintro (_|i) <;> rfl
  right_inv := by rintro ⟨a,h⟩; cases a using Fin.cases <;> rfl

/-- Graded map underlying the spatial projection from the universal incidence. -/
def spatialIncidenceGraded : G →+*ᵍ H :=
  (projectiveIncidenceGraded (X : Fin (n+1) → T)).comp (polyGradedMap (Fin (n+2)) (C : k →+* T))

@[simp] theorem spatialIncidenceGraded_X_succ (i : Fin (n+1)) :
    spatialIncidenceGraded k (X i.succ) = X i := by
  change aeval (R := T) (Fin.cons (linearIntercept (X : Fin (n+1) → T)) X)
    (MvPolynomial.map (C : k →+* T) (X i.succ)) = X i
  simp

@[simp] theorem spatialIncidenceGraded_X_zero :
    spatialIncidenceGraded (n := n) k (X 0) = linearIntercept (X : Fin (n+1) → T) := by
  change aeval (R := T) (Fin.cons (linearIntercept (X : Fin (n+1) → T)) X)
    (MvPolynomial.map (C : k →+* T) (X 0)) = _
  simp

@[simp] theorem spatialIncidenceGraded_C (r : k) :
    spatialIncidenceGraded (n := n) k (C r) = C (C r) := by
  change aeval (R := T) (Fin.cons (linearIntercept (X : Fin (n+1) → T)) X)
    (MvPolynomial.map (C : k →+* T) (C r)) = _
  simp

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem dehomogeneous_linearIntercept :
    setOneHom T n j (linearIntercept (X : Fin (n+1) → T)) = projectiveChartIntercept k j := by
  unfold linearIntercept projectiveChartIntercept
  rw [(setOneHom T n j).map_neg]
  have sums := map_sum (setOneHom T n j).toAddMonoidHom (fun i => C (X i) * X i) Finset.univ
  rw [show setOneHom T n j (∑ i : Fin (n+1), C (X i) * X i) = _ from sums]
  have mul (i : Fin (n+1)) : setOneHom T n j (C (X i) * X i) = C (X i) * setOneHom T n j (X i) := by
    rw [map_mul, setOneHom_C]
  change -(∑ i : Fin (n+1), setOneHom T n j (C (X i) * X i)) = _
  simp_rw [mul]
  rw [Fintype.sum_eq_add_sum_compl j, setOneHom_X_self, mul_one, neg_add_rev]
  have h (i : J) : setOneHom T n j (X i.val) = X i := setOneHom_X_ne _ _ _ _
  rw [Finset.sum_subtype _ (p := fun i => i ≠ j) (by simp) (fun i => C (X i) * setOneHom T n j (X i))]
  simp_rw [h]
  abel

/-- Ring map on the two standard projective charts of the spatial projection. -/
def projectiveChartLocalization : Away G (X j.succ) →+* Away H (X j) :=
  (awayCongr H (spatialIncidenceGraded_X_succ k j)).toRingHom.comp
    (Away.map (spatialIncidenceGraded k) (X j.succ))

theorem projectiveChartLocalization_mk (a : ℕ) (p : MvPolynomial (Fin (n+2)) k)
    (hp : p ∈ G (a • 1)) :
    projectiveChartLocalization k j (Away.mk G (X_mem_one k (n+1) j.succ) a p hp) =
      Away.mk H (X_mem_one T n j) a (spatialIncidenceGraded k p) ((spatialIncidenceGraded k).map_mem hp) := by
  rw [projectiveChartLocalization, RingHom.comp_apply, Away.map_mk, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, awayCongr_mk]

/-- Under the standard chart identifications this global morphism induces
the solved affine polynomial map. -/
theorem projectiveChartLocalization_coordinates :
    ((chartRetract T n j).comp (projectiveChartLocalization k j)).comp
      ((chartHom k (n+1) j.succ).comp (rename (spatialChartIndex j)).toRingHom) =
      projectiveChartMap k j := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [coeffToAway_eq_mk, projectiveChartLocalization_mk, chartRetract_mk, projectiveChartMap]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, chartHom_X,
      chartCoord, projectiveChartLocalization_mk, chartRetract_mk]
    cases i with
    | none => simpa [spatialChartIndex, projectiveChartMap] using dehomogeneous_linearIntercept k j
    | some i => simp [spatialChartIndex, projectiveChartMap, setOneHom_X_ne T n j i]

/-- The map between the rings of standard projective charts is smooth. -/
theorem projectiveChartLocalization_smooth : RingHom.Smooth (projectiveChartLocalization k j) := by
  let E := ((renameEquiv k (spatialChartIndex j)).toRingEquiv).trans (chartEquiv k (n+1) j.succ)
  let E' := chartEquiv T n j
  have retract (x : Away H (X j)) : chartRetract T n j x = E'.symm x := by
    obtain ⟨p, rfl⟩ := (chartHom_surjective T n j) x
    exact (DFunLike.congr_fun (chartRetract_comp_chartHom T n j) p).trans (E'.symm_apply_apply p).symm
  have comm (p : MvPolynomial (Option J) k) :
      E'.symm (projectiveChartLocalization k j (E p)) = projectiveChartMap k j p :=
    (retract _).symm.trans (DFunLike.congr_fun (projectiveChartLocalization_coordinates k j) p)
  have h : projectiveChartLocalization k j =
      (E'.toRingHom.comp (projectiveChartMap k j)).comp E.symm.toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨p,rfl⟩ := E.surjective x
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply] using congrArg E' (comm p)
  rw [h]
  exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective E.symm.bijective)
    (RingHom.Smooth.comp (projectiveChartMap_smooth k j) (RingHom.Smooth.of_bijective E'.bijective))

private theorem awayι_transport {A B : Type} [CommRing A] [CommRing B]
    {σ : Type} [SetLike σ A] [AddSubgroupClass σ A] {τ : Type} [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {ℬ : ℕ → τ} [GradedRing ℬ] (g : 𝒜 →+*ᵍ ℬ)
    (h : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    {x : A} (hx : x ∈ 𝒜 1) {y : B} (e : g x = y) :
    Proj.awayι ℬ y (e ▸ g.map_mem hx) one_pos ≫ Proj.map g h =
      Spec.map (CommRingCat.ofHom ((awayCongr ℬ e).toRingHom.comp (Away.map g x))) ≫
        Proj.awayι 𝒜 x hx one_pos := by
  subst y
  simpa [awayCongr] using Proj.awayι_comp_map g h one_pos x hx

/-- The projection of the *global* closed universal incidence to the spatial
projective space is smooth over every coefficient ring. -/
theorem projectiveIncidenceProjection_smooth :
    Smooth (projectiveIncidence (X : Fin (n+1) → T) ≫ projModelMap (n+1) (C : k →+* T)) := by
  let φ := spatialIncidenceGraded (n := n) k
  let hφ := HomogeneousIdeal.irrelevant_le_map_comp (irrelevant_le_map_polyGradedMap (Fin (n+2)) (C : k →+* T))
    (Proj.irrelevant_le_map_of_surjective _ (projectiveIncidenceGraded_surjective (X : Fin (n+1) → T)))
  change Smooth (Proj.map _ _ ≫ Proj.map _ _)
  rw [← Proj.map_comp]
  apply IsZariskiLocalAtSource.of_openCover (affineChartCover T n).openCover
  change ∀ j : Fin (n+1), Smooth (Proj.awayι H (X j) (X_mem_one T n j) one_pos ≫ Proj.map φ hφ)
  intro j
  have hj := awayι_transport φ hφ (X_mem_one k (n+1) j.succ) (spatialIncidenceGraded_X_succ k j)
  rw [hj]
  have : Smooth (Spec.map (CommRingCat.ofHom (projectiveChartLocalization k j))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (projectiveChartLocalization_smooth k j)
  change Smooth (Spec.map (CommRingCat.ofHom (projectiveChartLocalization k j)) ≫ _)
  infer_instance

end DimensionGrowth.BettiIncidenceBaseChange
