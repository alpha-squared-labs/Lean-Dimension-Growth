/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Specialization of the dimension of the image of a polynomial map.
Eliminating its graph gives a common finite cover by locally closed
charts over the coefficient ring. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll

theorem outputImageDimensionTests {R : Type} [CommRing R] {n f : ℕ}
    (Q : Fin f → Poly R n) (d : ℕ) : ∃ H : Finset R,
    ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ c ∈ H, φ c=0 ↔ ψ c=0) →
      (dimAtMost (Set.range (fun x i ↦ eval₂ φ x (Q i))) d ↔
       dimAtMost (Set.range (fun x i ↦ eval₂ ψ x (Q i))) d) := by
  classical
  let eqs (i : Fin f) : Poly (Poly R f) n := map C (Q i) - C (X i)
  obtain ⟨T,real⟩ := chart_elimination_over_parameters (1 : Poly (Poly R f) n) eqs
  let e := Fintype.equivFin ↥T
  let W (i : Fin (Fintype.card ↥T)) := (e.symm i).val
  let piece {L : Type} [Field L] (ρ : R →+* L) (i) :=
    {y : Vec L f | (∀ j,eval₂ ρ y ((W i).g j)=0) ∧ eval₂ ρ y (W i).f≠0}
  have cover {L : Type} [Field L] [IsAlgClosed L] (ρ : R →+* L) :
      Set.range (fun x i ↦ eval₂ ρ x (Q i)) = ⋃ i, piece ρ i := by
    ext y
    let ev := eval₂Hom ρ y
    have comp : ev.comp C=ρ := RingHom.ext fun _ ↦ eval₂_C ..
    have graph (x : Vec L n) (i : Fin f) : eval₂ ev x (eqs i)=0 ↔ eval₂ ρ x (Q i)=y i := by
      change (eval₂Hom ev x) _=0 ↔ _
      simp only [eqs,map_sub,eval₂Hom_C,sub_eq_zero]
      change eval₂ ev x (map C (Q i))=ev (X i) ↔ _
      rw [eval₂_map,comp,show ev (X i)=y i from eval₂_X ..]
    have result := real L ev
    simp only [graph,eval₂_one] at result
    rw [Set.mem_range,Set.mem_iUnion]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨V,hV,h⟩ := result.mp ⟨x,fun i ↦ congrFun hx i,one_ne_zero⟩
      refine ⟨e ⟨V,hV⟩,?_⟩
      change (∀ j,ev ((e.symm (e ⟨V,hV⟩)).val.g j)=0) ∧ ev (e.symm (e ⟨V,hV⟩)).val.f≠0
      rw [e.symm_apply_apply]
      exact h
    · rintro ⟨i,hi⟩
      obtain ⟨x,hx⟩ := result.mpr ⟨W i,(e.symm i).property,hi⟩
      exact ⟨x,funext hx.1⟩
  choose H test using fun i ↦ chartDimension_reductionTests (W i).f (W i).g d
  refine ⟨Finset.univ.biUnion H,?_⟩
  intro k l _ _ _ _ φ ψ same
  have per (i) : dimAtMost (piece φ i) d ↔ dimAtMost (piece ψ i) d :=
    test i k l φ ψ (fun c hc ↦ same c (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩))
  have unionDim {L : Type} [Field L] [IsAlgClosed L] (ρ : R →+* L) :
      dimAtMost (⋃ i, piece ρ i) d ↔ ∀ i, dimAtMost (piece ρ i) d :=
    ⟨fun h i ↦ dimAtMost_subset (Set.subset_iUnion _ i) h,dimAtMost_iUnion_fin _⟩
  rw [cover,cover,unionDim,unionDim]
  exact forall_congr' per

end DimensionGrowth.SingleLineCubicScroll
