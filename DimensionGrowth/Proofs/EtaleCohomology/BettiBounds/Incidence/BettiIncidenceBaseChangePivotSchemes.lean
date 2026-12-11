/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeIndexedCharts
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangePivotAlgebra
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjectiveCover

/-! The solved affine intercept diagram is cartesian on the actual standard
nonleading spatial pivot of the projective universal hyperplane. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial
open Stacks.ProjectiveCohomology
open Stacks.AlgebraicGeometry.ProjPolyChart (setOneHom setOneHom_C setOneHom_X_self setOneHom_X_ne)

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [CommRing k] {n : ℕ} (j : Fin (n+1))
local notation "J" => {i : Fin (n+1) // i ≠ j}
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "S" => MvPolynomial (Option J) k
local notation "A" => MvPolynomial J S
local notation "W" => MvPolynomial (Option J) T
local notation "B" => MvPolynomial J T
local notation "f" => projectiveChartSolvedCoefficient k j
local notation "c" => indexedChart j.succ (spatialChartIndex j)
local notation "h" => indexedChart j (Equiv.refl J) T
local notation "ι" => projectiveIncidence (X : Fin (n+1) → T)

private theorem dehom_named_C (R : Type) [CommRing R] (r : R) :
    indexedDehom j.succ (spatialChartIndex j) R (C r) = C r := by simp [indexedDehom]

private theorem dehom_named_head (R : Type) [CommRing R] :
    indexedDehom j.succ (spatialChartIndex j) R (X 0) = X none := by
  simp [indexedDehom, setOneHom, spatialChartIndex, (Fin.succ_ne_zero _).symm]

private theorem dehom_named_pivot (R : Type) [CommRing R] :
    indexedDehom j.succ (spatialChartIndex j) R (X j.succ) = 1 := by simp [indexedDehom]

private theorem dehom_named_tail (R : Type) [CommRing R] (i : J) :
    indexedDehom j.succ (spatialChartIndex j) R (X i.val.succ) = X (some i) := by
  simp [indexedDehom, setOneHom, spatialChartIndex, i.property]

private theorem dehom_refl (p : MvPolynomial (Fin (n+1)) T) :
    indexedDehom j (Equiv.refl J) T p = setOneHom T n j p := by simp [indexedDehom]

/-- The inclusion of the hyperplane in the ambient projective space has
the computed coordinate map on their actual standard open immersions. -/
theorem relativePivotCoordinates_square :
    h ≫ ι = Spec.map (CommRingCat.ofHom (relativePivotCoordinates k j)) ≫ c T := by
  apply indexedChart_naturality j.succ (spatialChartIndex j) j (Equiv.refl J)
    (projectiveIncidenceGraded X) (Proj.irrelevant_le_map_of_surjective _ (projectiveIncidenceGraded_surjective X))
  · change aeval (R := T) (Fin.cons (linearIntercept (X : Fin (n+1) → T)) X) (X j.succ) = X j
    simp
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehom_named_C, dehom_refl, projectiveIncidenceGraded, relativePivotCoordinates]
    · intro t
      cases t using Fin.cases with
      | zero => simp [dehom_named_head, dehom_refl, projectiveIncidenceGraded, relativePivotCoordinates,
          dehomogeneous_linearIntercept]
      | succ i =>
        by_cases e : i = j
        · subst i
          simp [dehom_named_pivot, dehom_refl, projectiveIncidenceGraded]
        · simpa only [RingHom.comp_apply, GradedRingHom.coe_toRingHom, dehom_refl, dehom_named_tail j T ⟨i,e⟩,
            projectiveIncidenceGraded, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Fin.cons_succ,
            relativePivotCoordinates, eval₂Hom_X', Option.elim_some] using setOneHom_X_ne T n j ⟨i,e⟩

/-- The ambient pivot chart is a chart over the spatial base with its
original spatial coordinates; the projection forgets the dual coefficients. -/
theorem ambientPivotCoordinates_overSpatial :
    c T ≫ projModelMap (n+1) (C : k →+* T) = Spec.map (CommRingCat.ofHom (MvPolynomial.map (C : k →+* T) : S →+* W)) ≫ c k := by
  apply indexedChart_naturality j.succ (spatialChartIndex j) j.succ (spatialChartIndex j)
    (polyGradedMap _ C) (irrelevant_le_map_polyGradedMap _ C)
  · exact map_X _ _
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [polyGradedMap, dehom_named_C]
    · intro t
      cases t using Fin.cases with
      | zero => simp [polyGradedMap, dehom_named_head]
      | succ i =>
        by_cases e : i = j
        · subst i; simp [polyGradedMap, dehom_named_pivot]
        · simp [polyGradedMap, dehom_named_tail j T ⟨i,e⟩, dehom_named_tail j k ⟨i,e⟩]

/-- The projective pivot chart expressed in the translated-line coordinates. -/
def pivotAmbient := Spec.map (@CommRingCat.ofHom W (Polynomial A) _ _ (ambientPivotEquiv k j).toRingHom) ≫ c T

/-- The same chart on the hyperplane, with the pivot coefficient solved. -/
def pivotHyperplane := Spec.map (CommRingCat.ofHom (projectiveChartEquiv k j).symm.toRingHom) ≫ h

instance : IsOpenImmersion (pivotAmbient k j) := by
  have : IsIso (@CommRingCat.ofHom W (Polynomial A) _ _ (ambientPivotEquiv k j).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (ambientPivotEquiv k j).bijective
  unfold pivotAmbient; infer_instance

instance : IsOpenImmersion (pivotHyperplane k j) := by
  have : IsIso (CommRingCat.ofHom (projectiveChartEquiv k j).symm.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (projectiveChartEquiv k j).symm.bijective
  unfold pivotHyperplane; infer_instance

theorem pivotAmbient_opensRange : (pivotAmbient k j).opensRange = Proj.basicOpen (polyGrading T (n+1)) (X j.succ) := by
  have : IsIso (@CommRingCat.ofHom W (Polynomial A) _ _ (ambientPivotEquiv k j).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (ambientPivotEquiv k j).bijective
  exact (Hom.opensRange_comp_of_isIso _ _).trans (indexedChart_opensRange _ _)

theorem pivotHyperplane_opensRange : (pivotHyperplane k j).opensRange = Proj.basicOpen (polyGrading T n) (X j) := by
  have : IsIso (CommRingCat.ofHom (projectiveChartEquiv k j).symm.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (projectiveChartEquiv k j).symm.bijective
  exact (Hom.opensRange_comp_of_isIso _ _).trans (indexedChart_opensRange _ _)

/-- Actual cartesian chart of the original global normalized incidence. -/
theorem pivotHyperplane_isPullback :
    IsPullback (Spec.map (@CommRingCat.ofHom (Polynomial A) A _ _ (Polynomial.evalRingHom f))) (pivotHyperplane k j) (pivotAmbient k j) ι := by
  apply IsOpenImmersion.isPullback
  · simp only [pivotHyperplane, pivotAmbient, Category.assoc, relativePivotCoordinates_square]
    rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (ambientPivotEquiv_onHyperplane k j).symm
  · rw [pivotAmbient_opensRange, pivotHyperplane_opensRange, projectiveIncidence_preimagePivot]

/-- Retention of the original spatial projection after identifying the
projective chart with the polynomial line over the parameter-extended
spatial affine chart. -/
theorem pivotAmbient_overSpatial :
    pivotAmbient k j ≫ projModelMap (n+1) (C : k →+* T) =
      Spec.algebraMap A (Polynomial A) ≫ Spec.map (CommRingCat.ofHom (C : S →+* A)) ≫ c k := by
  simp only [pivotAmbient, Category.assoc, ambientPivotCoordinates_overSpatial]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc]
  change _ = (Spec.map _ ≫ Spec.map _) ≫ _
  rw [← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (ambientPivotEquiv_overSpatial k j)

end DimensionGrowth.BettiIncidenceBaseChange
