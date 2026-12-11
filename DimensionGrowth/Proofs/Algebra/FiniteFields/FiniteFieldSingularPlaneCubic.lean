/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicPoint
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! The singular affine plane cubic branch of the Paredes--Sasyk
residue point bound. Projection uses the unique geometric singularity,
which is rational over a finite field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A geometrically irreducible affine plane cubic with an affine geometric
singularity has at most `q+2` affine rational points in every characteristic. -/
theorem finiteField_singularPlaneCubic_card {k : Type} [Field k] [Fintype k]
    (F : Poly k 2) (deg : F.totalDegree = 3) (irr : Irreducible (geometric F))
    (sing : (singularCone (geometric F)).Nonempty) :
    {x : Vec k 2 | eval x F = 0}.ncard ≤ Fintype.card k+2 := by
  classical
  obtain ⟨v,hv,_⟩ := singularPlaneCubic_descends F deg irr sing
  let p := affineTranslate v F
  let Q := homogeneousComponent 2 p
  let G := homogeneousComponent 3 p
  let forms := singularCubicParameters v Q G
  let recover (y : Point k 2) (i : Fin 2) :=
    eval y.rep (forms i.castSucc) / eval y.rep (forms (Fin.last 2))
  have parts : p = Q+G := singularAffineCubic_parts deg hv
  have common := (singularPlaneCubic_directions deg irr hv).2
  have cover : {x | eval x F = 0} ⊆ {v} ∪ Set.range recover := by
    intro x hx
    by_cases eq : x = v
    · exact Or.inl eq
    have diff := sub_ne_zero.mpr eq
    have on : eval (x-v) (Q+G) = 0 := by
      rw [← parts,show p = affineTranslate v F from rfl,affineTranslate_eval,sub_add_cancel]
      exact hx
    have back := (singularCubicParameters_recover diff (homogeneousComponent_mem 2 p)
      (homogeneousComponent_mem 3 p) common on).2
    exact Or.inr ⟨Projectivization.mk k (x-v) diff,funext back⟩
  have count : Nat.card (Point k 2) = Fintype.card k+1 := by
    have c := Projectivization.card_of_finrank k (Vec k 2) (finrank_fin_fun k)
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add,
      Nat.card_eq_fintype_card,add_comm] using c
  have images : (Set.range recover).ncard ≤ Fintype.card k+1 := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.finite_univ : (Set.univ : Set (Point k 2)).Finite)).trans_eq
      ((Set.ncard_univ _).trans count)
  exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le ..).trans (by
    rw [Set.ncard_singleton]; omega))

end DimensionGrowth
