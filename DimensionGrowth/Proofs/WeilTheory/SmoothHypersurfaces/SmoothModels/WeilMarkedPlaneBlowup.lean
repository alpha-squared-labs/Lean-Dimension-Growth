/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilStrictTransformCoordinates

/-! The two genuine charts of the blowup of the two marked coordinate
axes, including the transforms of both markings. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.MoreMorphisms
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R]

abbrev coordinateAxisMark (i : Fin 2) := affineBoundaryIdeal (Ideal.span {(X i : Poly R 2)})
abbrev markedPlaneCentre := coordinateAxisMark R 0 ⊔ coordinateAxisMark R 1
abbrev planeSubstitution (i : Fin 2) := if i = 0 then boundaryBlowupFirst R else boundaryBlowupSecond R

private theorem centreEquation : markedPlaneCentre R = affineBoundaryIdeal (Ideal.span (Set.range (X : Fin 2 → Poly R 2))) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp only [markedPlaneCentre,coordinateAxisMark,Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,
    affineBoundaryIdeal_top,← Ideal.map_sup,← Ideal.span_union]
  congr 2
  ext f
  constructor
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp

private theorem renamedCentre : (markedPlaneCentre R).comap (Spec.map (CommRingCat.ofHom (boundaryPlaneCoordinates R))) =
    coordinateIdeal R 0 2 := by
  rw [centreEquation,affineBoundaryIdeal_pull]
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [show (coordinateIdeal R 0 2).ideal _ = _ from coordinateIdeal_ideal_top R 0 2]
  have eq : (boundaryPlaneCoordinates R) ∘ (X : Fin 2 → Poly R 2) = fun i ↦ X (Sum.inr i) := by
    funext i
    simp [boundaryPlaneCoordinates]
  have h : (Ideal.span (Set.range (X : Fin 2 → Poly R 2))).map (boundaryPlaneCoordinates R) = coordinateRingIdeal R 0 2 := by
    rw [Ideal.map_span,← Set.range_comp,eq]
    rfl
  rw [affineBoundaryIdeal_top,h]
  rfl

/-- Covering of the blowup in the ordinary two-variable plane, over its
original coordinate ring. -/
theorem markedPlaneAtlas :
    ∃ u : Fin 2 → (Spec (.of (Poly R 2)) ⟶ Stacks.Blowup.blowUp (markedPlaneCentre R)),
      (∀ i, IsOpenImmersion (u i)) ∧ (∀ y, ∃ i x, u i x = y) ∧ ∀ i,
        u i ≫ Stacks.Blowup.blowUpToBase (markedPlaneCentre R) =
          Spec.map (CommRingCat.ofHom (planeSubstitution R i).toRingHom) := by
  let e := ((renameEquiv R (Equiv.emptySum (Fin 0) (Fin 2))).symm).toRingEquiv
  let g := Spec.map (CommRingCat.ofHom (boundaryPlaneCoordinates R))
  have : IsIso g := inferInstanceAs (IsIso (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom)
  have h := flatBoundaryBlowup g (markedPlaneCentre R)
  rw [show (markedPlaneCentre R).comap g = _ from renamedCentre R] at h
  obtain ⟨h,sq⟩ := h
  have : IsIso h := sq.isIso_snd_of_isIso
  obtain ⟨u,op,cover,charts⟩ := coordinateBoundaryAtlas R
  refine ⟨fun i ↦ u i ≫ h,fun i ↦ inferInstanceAs (IsOpenImmersion (u i ≫ h)),?_,?_⟩
  · intro y
    obtain ⟨i,x,hx⟩ := cover (inv h y)
    refine ⟨i,x,?_⟩
    change h (u i x) = y
    rw [hx]
    exact congrArg (fun m : _ ⟶ Stacks.Blowup.blowUp (markedPlaneCentre R) ↦ m y) (IsIso.inv_hom_id h)
  · intro i
    rw [Category.assoc,← sq.w]
    by_cases hi : i = 0 <;> simpa only [g,planeSubstitution,hi,ite_true,ite_false] using charts i

private theorem affineBoundaryIdeal_sup {A : Type} [CommRing A] (I J : Ideal A) :
    affineBoundaryIdeal (I ⊔ J) = affineBoundaryIdeal I ⊔ affineBoundaryIdeal J := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,affineBoundaryIdeal_top,affineBoundaryIdeal_top,affineBoundaryIdeal_top,Ideal.map_sup]

abbrev residualMark (i j : Fin 2) : Poly R 2 := if j = i then 1 else X j

private theorem pullMarkedVariable (i j : Fin 2) : planeSubstitution R i (X j) = X i * residualMark R i j := by
  fin_cases i <;> fin_cases j <;> simp [planeSubstitution,residualMark,boundaryBlowupFirst,boundaryBlowupSecond,mul_comm]

/-- In the chart based on xᵢ the exceptional marking has equation xᵢ.
The strict transform of the i-th axis is empty there and that of the
other axis is its namesake coordinate hyperplane. -/
theorem markedPlaneChartIdeals [IsDomain R] [IsNoetherianRing R] (i : Fin 2)
    (s : Spec (.of (Poly R 2)) ⟶ Stacks.Blowup.blowUp (markedPlaneCentre R)) [Flat s]
    (chart : s ≫ Stacks.Blowup.blowUpToBase (markedPlaneCentre R) = Spec.map (CommRingCat.ofHom (planeSubstitution R i).toRingHom)) :
    (Stacks.Blowup.exceptionalIdeal (markedPlaneCentre R)).comap s = coordinateAxisMark R i ∧
      ∀ j : Fin 2, (strictBoundaryIdeal (coordinateAxisMark R j) (markedPlaneCentre R)).comap s =
        affineBoundaryIdeal (Ideal.span {residualMark R i j}) := by
  let p := Stacks.Blowup.blowUpToBase (markedPlaneCentre R)
  have total (j : Fin 2) : (coordinateAxisMark R j).comap (s ≫ p) =
      affineBoundaryIdeal (Ideal.span {(X i : Poly R 2)*residualMark R i j}) := by
    rw [chart,affineBoundaryIdeal_pull,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun v : Poly R 2 ↦ affineBoundaryIdeal (Ideal.span {v})) (pullMarkedVariable R i j)
  have exc : (Stacks.Blowup.exceptionalIdeal (markedPlaneCentre R)).comap s = coordinateAxisMark R i := by
    change ((markedPlaneCentre R).comap p).comap s = _
    rw [← Scheme.IdealSheafData.comap_comp]
    change (coordinateAxisMark R 0 ⊔ coordinateAxisMark R 1).comap (s ≫ p) = _
    rw [Scheme.IdealSheafData.comap_sup,total,total,← affineBoundaryIdeal_sup]
    change affineBoundaryIdeal _ = affineBoundaryIdeal (Ideal.span {(X i : Poly R 2)})
    apply congrArg (affineBoundaryIdeal (A := Poly R 2))
    fin_cases i <;> simp [residualMark] <;> exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  refine ⟨exc,fun j ↦ ?_⟩
  have nd : ¬ (X i : Poly R 2) ∣ residualMark R i j := by
    by_cases h : j = i
    · simp only [residualMark,ite_eq_left h]
      exact (prime_X (R := R) (i := i)).not_isUnit ∘ isUnit_of_dvd_one
    · simpa only [residualMark,ite_eq_right h,X_dvd_X] using Ne.symm h
  exact strictBoundaryAffineChart _ _ s (X i) (residualMark R i j) 1 prime_X nd (by simpa only [pow_one] using total j) exc

end DimensionGrowth.WeilDeformation
