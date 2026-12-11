/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBlowupChartPresentation
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryFlatChange
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryChartClosure

/-! Both charts of the coordinate centre form an open covering of the
Rees-algebra blowup used for the global boundary modification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.MoreMorphisms
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R]
local notation "A₂" => Poly R 2
local notation "V₂" => MvPolynomial (Fin 0 ⊕ Fin 2) R
local notation "I₂" => coordinateIdeal R 0 2
abbrev boundaryPlaneCoordinates := (rename (R := R) (Sum.inr : Fin 2 → Fin 0 ⊕ Fin 2)).toRingHom

/-- This covering statement includes the original coordinate pair and the
global structure morphism of the chosen blowup. -/
theorem coordinateBoundaryAtlas :
    ∃ u : Fin 2 → (Spec (.of (A₂)) ⟶ Stacks.Blowup.blowUp (I₂)),
      (∀ i, IsOpenImmersion (u i)) ∧ (∀ y, ∃ i x, u i x = y) ∧ ∀ i,
      u i ≫ Stacks.Blowup.blowUpToBase (I₂) ≫ Spec.map (CommRingCat.ofHom (boundaryPlaneCoordinates R)) =
        Spec.map (CommRingCat.ofHom (if i = 0 then (boundaryBlowupFirst R).toRingHom else
          (boundaryBlowupSecond R).toRingHom)) := by
  choose e he using coordinateIntersectionBlowup_chart R
  let c (i : Fin 2) := blowupChartι (I₂) (topAffineOpen R 0 2) (coordinateIdealSection R 0 2 i)
  let s (i : Fin 2) := Scheme.Spec.mapIso (e i).toCommRingCatIso.op
  let t := Stacks.Blowup.blowUpIso (I₂)
  let u (i : Fin 2) := (s i).hom ≫ c i ≫ t.inv
  refine ⟨u,fun i ↦ inferInstanceAs (IsOpenImmersion ((s i).hom ≫ c i ≫ t.inv)),?_,?_⟩
  · intro y
    obtain ⟨i,z,h⟩ := exists_mem_range_coordinateBlowupChart R 0 2 (t.hom y)
    refine ⟨i,(s i).inv z,?_⟩
    change t.inv (c i ((s i).hom ((s i).inv z))) = y
    have sz : (s i).hom ((s i).inv z) = z := congrArg (fun f : (Spec (.of (coordinateBlowupChartRing R 0 2 i))) ⟶ _ ↦ f z) (s i).inv_hom_id
    rw [sz,show c i z = t.hom y from h]
    exact congrArg (fun f : Stacks.Blowup.blowUp (I₂) ⟶ _ ↦ f y) t.hom_inv_id
  · intro i
    have over : t.inv ≫ Stacks.Blowup.blowUpToBase (I₂) = AlgebraicGeometry.blowUpToBase (I₂) := by
      rw [Iso.inv_comp_eq,Stacks.Blowup.blowUpIso_hom_comp]
    have chart : c i ≫ AlgebraicGeometry.blowUpToBase (I₂) =
        Spec.map (CommRingCat.ofHom (coordinateBlowupChartStructureMap R 0 2 i)) := by
      dsimp only [c]
      rw [blowupChartι_comp_blowUpToBase,IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv,← Spec.map_comp]
      rfl
    have pull : ((e i).toRingHom.comp (coordinateBlowupChartStructureMap R 0 2 i)).comp (boundaryPlaneCoordinates R) =
        (if i = 0 then (boundaryBlowupFirst R).toRingHom else (boundaryBlowupSecond R).toRingHom) := by
      apply RingHom.ext
      intro a
      change (e i) (coordinateBlowupChartStructureMap R 0 2 i ((rename Sum.inr) a)) = _
      exact (he i a).trans (by by_cases h : i = 0 <;> simp only [h,ite_eq_left] <;> rfl)
    simp only [u,Category.assoc,← Category.assoc t.inv,over,← Category.assoc (c i),chart]
    change Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫ Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg (fun v ↦ Spec.map (CommRingCat.ofHom v)) pull

end DimensionGrowth.WeilDeformation
