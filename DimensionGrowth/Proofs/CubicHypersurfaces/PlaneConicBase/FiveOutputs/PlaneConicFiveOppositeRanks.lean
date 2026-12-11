/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! Displacement ranks for the unmasked opposite scalar of the count for four normal variables
with positive-dimensional base. All frame coordinates may lie in the algebraic closure of the
residue field. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)]
variable (M : NormalForms k 4 5) (A : Mat k 3) (sym : A.IsSymm)
variable (outputs : ∀ p,M.mapValue p=planeConicFiveValues A p)

include sym outputs in
/-- The entire mixed block, including the conic derivative on the marked plane. -/
theorem planeConicFive_jacobian_apply (p u : Vec k 4) :
    jacobian M.outputs p *ᵥ u =
      Fin.cons (dot ((2:k) • (A *ᵥ Fin.tail p)) (Fin.tail u)) (p 0 • u+u 0 • p) := by
  have add := fun i ↦ quadric_normalIncrement (M.quadratic i) u p
  have read (i) : (jacobian M.outputs p *ᵥ u) i=M.mapValue (u+p) i - M.mapValue u i - M.mapValue p i := by
    change (jacobian M.outputs p).row i ⬝ᵥ u=_
    rw [M.jacobian_quadric_row]
    change _=eval (u+p) (M.outputs i)-eval u (M.outputs i)-eval p (M.outputs i)
    linear_combination -(add i)
  have tails : Fin.tail (u+p)=Fin.tail u + Fin.tail p := rfl
  funext i
  rw [read,outputs,outputs,outputs]
  cases i using Fin.cases with
  | zero =>
    change quad A (Fin.tail (u+p))-quad A (Fin.tail u)-quad A (Fin.tail p)=_
    rw [tails,add_comm (Fin.tail u)]
    have inc := quadratic_difference A sym (0 : Vec k 3) (Fin.tail p) (Fin.tail u)
    change quad A _ + (0 : Vec k 3) ⬝ᵥ _ - (quad A _ + (0 : Vec k 3) ⬝ᵥ _) = (quad A _ + (0 : Vec k 3) ⬝ᵥ _) + _ ⬝ᵥ _ at inc
    simp only [zero_dotProduct,add_zero] at inc
    change _= ((2:k) • (A *ᵥ Fin.tail p)) ⬝ᵥ Fin.tail u
    linear_combination inc
  | succ j =>
    change (u 0+p 0)*(u j+p j)-u 0*u j-p 0*p j=p 0*u j+u 0*p j
    ring

include sym outputs in
/-- Off the marked plane the mixed block has full normal rank. -/
theorem planeConicFive_jacobian_offPlane (p : Vec k 4) (nz : p 0≠0) :
    (jacobian M.outputs p).rank=4 := by
  let J := (jacobian M.outputs p).mulVecLin
  have inj : Function.Injective J := (injective_iff_map_eq_zero J).mpr fun u dead ↦ by
    have eq := (planeConicFive_jacobian_apply M A sym outputs p u).symm.trans dead
    have entries (j : Fin 4) : p 0*u j+u 0*p j=0 := congrFun eq j.succ
    have first : u 0=0 := by
      have vanish : 2*(p 0*u 0)=0 := by linear_combination entries 0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left (NeZero.ne _))).resolve_left nz
    exact funext fun j ↦ (mul_eq_zero.mp (by simpa [first] using entries j : p 0*u j=0)).resolve_left nz
  exact (finrank_range_mulVecLin _).symm.trans ((LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun ..))

include sym outputs in
/-- On the marked plane, a displacement outside the radical of the conic
supplies two independent mixed derivatives. -/
theorem planeConicFive_jacobian_offRadical (p : Vec k 4) (plane : p 0=0)
    (live : A *ᵥ Fin.tail p≠0) : 2≤(jacobian M.outputs p).rank := by
  classical
  let J := (jacobian M.outputs p).mulVecLin
  let v : Vec k 4 := Fin.cons (1:k) (0 : Vec k 3)
  obtain ⟨i,hit⟩ := Function.ne_iff.mp live
  let u : Vec k 4 := Fin.cons (0:k) (Pi.single i 1 : Vec k 3)
  have value (z : Vec k 4) : J z=Fin.cons (dot ((2:k) • (A *ᵥ Fin.tail p)) (Fin.tail z)) (z 0 • p) := by
    change jacobian M.outputs p *ᵥ z=_
    simpa only [plane,zero_smul,zero_add] using planeConicFive_jacobian_apply M A sym outputs p z
  have htail (j : Fin 4) : J v j.succ=p j := by rw [value];simp [v]
  have head : J u 0≠0 := by
    rw [value]
    change ((2:k) • (A *ᵥ Fin.tail p)) ⬝ᵥ Pi.single i 1≠0
    rw [dotProduct_single_one]
    exact mul_ne_zero (NeZero.ne (2:k)) hit
  have hzero (j : Fin 4) : J u j.succ=0 := by rw [value];simp [u]
  have pn : p≠0 := fun e ↦ live (by rw [e,show Fin.tail (0 : Vec k 4)=(0 : Vec k 3) from rfl,mulVec_zero])
  obtain ⟨j,pj⟩ := Function.ne_iff.mp pn
  by_contra! low
  have span : k ∙ J u = J.range := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr
    (LinearMap.mem_range_self J u)) (show finrank k J.range ≤ finrank k (k ∙ J u) by
      rw [finrank_span_singleton (fun e ↦ head (congrFun e 0)),finrank_range_mulVecLin];omega)
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ LinearMap.mem_range_self J v)
  have val := congrFun eq j.succ
  change c*J u j.succ=J v j.succ at val
  rw [hzero,htail,mul_zero] at val
  exact pj val.symm

end DimensionGrowth
