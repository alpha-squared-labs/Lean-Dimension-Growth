/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldLinearContact
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilFullHessian

/-! A generically finite normal map supplies a mixed Hessian minor at a
geometric zero of the cubic. Its rank can also be detected on a fixed
grid in the original coordinates. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- At a parameter where a chosen output is active and the Jacobian
has full column rank, varying its free coefficient produces a cubic
zero with Hessian rank at least twice the number of normal variables. -/
theorem NormalForms.genericallyFinite_sectionHessian {k : Type} [Field k]
    [CharZero k] [IsAlgClosed k] {n t f : ℕ} {F : Poly k n} (M : NormalForms k t f)
    (hom : F.IsHomogeneous 3) (model : M.hasModel F) (finite : M.genericallyFinite)
    (j : Fin f) : ∃ x, eval x F = 0 ∧ 2*t ≤ (hessian F x).rank := by
  obtain ⟨P,np,fibres⟩ := normalOutputs_finiteOpen M finite
  obtain ⟨z,active,full⟩ := finiteOpenFibres_fullJacobian M.outputs P np fibres
    (M.outputs j) (M.independent.ne_zero j)
  obtain ⟨x,on,rank⟩ := normalModel_sectionHessian_of_jacobian hom M model id j z active
  exact ⟨x,on,(Nat.mul_le_mul_left 2 full).trans rank⟩

/-- For a geometric normal presentation, a Hessian minor of the same
order is nonzero on the ground-field grid with entries from 0 to 2t. -/
theorem genericallyFiniteNormal_gridHessian {K : Type} [Field K] [CharZero K]
    {n t f : ℕ} {F : Poly K n} (hom : F.IsHomogeneous 3)
    (shape : geomNormal F t f NormalForms.genericallyFinite) (j : Fin f) :
    ∃ v : Fin n → Fin (2*t+1), 2*t ≤ (hessian F (fun i ↦ ((v i).val : K))).rank := by
  obtain ⟨M,model,finite⟩ := shape
  obtain ⟨x,_,rank⟩ := M.genericallyFinite_sectionHessian (hom.map _) model finite j
  exact cubicHessian_gridWitness hom ⟨x,rank⟩

end DimensionGrowth
