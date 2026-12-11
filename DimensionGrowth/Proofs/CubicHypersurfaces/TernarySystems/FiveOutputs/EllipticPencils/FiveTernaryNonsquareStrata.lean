/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryNonsquareLines
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence

/-! The high two-endpoint stratum for either base-point-free five-output
projection, in the original source and frequency coordinates. -/

public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

private theorem rankTwoLine_dimension (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5) :
    dimAtMost {z : Vec k (3+5) | S (front z) 2=0 ∧ T (back z) 2=0 ∧ T (back z) 3=0 ∧ T (back z) 4=0} 4 := by
  let P : Vec k (3+5) →ₗ[k] Vec k 3 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 5)
  let V : Vec k (3+5) →ₗ[k] Vec k 5 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 3)
  let U := S.toLinearMap.comp P
  let W := T.toLinearMap.comp V
  let J : Vec k (3+5) →ₗ[k] Vec k 4 := LinearMap.pi ![(LinearMap.proj 2).comp U,
    (LinearMap.proj 2).comp W,(LinearMap.proj 3).comp W,(LinearMap.proj 4).comp W]
  have value (z : Vec k (3+5)) : J z=![S (front z) 2,T (back z) 2,T (back z) 3,T (back z) 4] := by
    funext i; fin_cases i <;> rfl
  have onto : Function.Surjective J := by
    intro x
    let p := S.symm ![0,0,x 0]
    let v := T.symm ![0,0,x 1,x 2,x 3]
    refine ⟨Fin.append p v,?_⟩
    rw [value,show front (Fin.append p v)=p from funext (Fin.append_left p v),
      show back (Fin.append p v)=v from funext (Fin.append_right p v)]
    simp only [p,v,S.apply_symm_apply,T.apply_symm_apply]
    funext i; fin_cases i <;> rfl
  have rank := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have four : finrank k J.ker=4 := by omega
  apply dimAtMost_subset _ (four ▸ affineLinearFibre_dimension J 0)
  rintro z ⟨a,b,c,d⟩
  change J z=0
  rw [value]
  funext i; fin_cases i <;> assumption

/-- In eight parameters the high endpoint fibre has codimension at least
four, for both ranks of a base-point-free projection. The zero
displacement and the entire rank-two exceptional line are included. -/
theorem fiveTernary_nonsquareCentre_codimension (M : NormalForms k 3 5)
    (κ : k) (two : (2:k)≠0) (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (model : ∀ x, T (M.mapValue x)=ternaryNonsquareCentreMap κ (S x)) :
    codimAtLeast {z : Vec k (3+5) | 2≤affineDim (twoEndpointFiber M (front z) (back z))} 4 := by
  have combined := dimAtMost_union (dimAtMost_union (ternaryEndpoint_proportional_dimension M)
    (rankTwoLine_dimension S T)) (fiveTernary_squareCentre_axisDimension M)
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_subset ?_ combined)⟩
  intro z hz
  by_cases zero : front z=0
  · exact Or.inr ⟨congrFun zero 0,congrFun zero 1,hz⟩
  rcases fiveTernary_nonsquareCentre_alignment M κ two S T model (front z) (back z) zero hz with prop | ⟨_,h⟩
  · exact Or.inl (Or.inl prop)
  exact Or.inl (Or.inr h)

end DimensionGrowth
