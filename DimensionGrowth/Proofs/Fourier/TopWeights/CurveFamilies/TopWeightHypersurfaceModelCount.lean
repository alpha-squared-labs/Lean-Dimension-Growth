/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightHypersurfaceTateClass
public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Field-valued points of the hypersurface coordinate ring in every
positive degree, including the linear hypersurface. -/
public noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem linearParameter_count {L : Type} [Field L] [Fintype L] {d : ℕ}
    (P : Poly L (d+1)) (deg : P.totalDegree = 1) :
    ({z | eval z P = 0} : Set _).ncard = Fintype.card L^d := by
  classical
  obtain ⟨v,nv,form⟩ := affine_linear_of_degree_one P deg
  let e := dotProductEquiv L (Fin (d+1))
  let f := e v
  have nf : f ≠ 0 := fun z ↦ nv (e.injective (z.trans e.map_zero.symm))
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [Module.finrank_fin_fun] at dim
  let a := -(P.coeff 0)
  have setEq : {z | eval z P = 0} = f ⁻¹' {a} := by
    ext z
    change eval z P = 0 ↔ f z = a
    have value : eval z P = P.coeff 0 + dot v z := by
      calc
        _ = eval z (C (P.coeff 0) + linForm v) := congrArg (eval z) form
        _ = _ := by
          simp only [eval_add,eval_C,linForm,eval_sum,eval_mul,eval_X,dot]
    rw [value]
    change _ ↔ dot v z = -(P.coeff 0)
    rw [add_eq_zero_iff_neg_eq,eq_comm]
  rw [setEq,←Nat.card_coe_set_eq]
  let iso := AddMonoidHom.fiberEquivKerOfSurjective (f:=f.toAddMonoidHom) (LinearMap.surjective nf) a
  change Nat.card (f.toAddMonoidHom ⁻¹' {a}) = _
  rw [Nat.card_congr iso]
  change Nat.card f.ker = _
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=L),show Module.finrank L f.ker = d by omega]

variable {k : Type} [Field k] [Fintype k] {u : ℕ} (P : Poly k (u+2))
local notation "H" => Poly k (u+2) ⧸ Ideal.span {P}

omit [Fintype k] in
private theorem hypersurfaceRing_count (L : Type) [Field L] [Fintype L] [Algebra k L] :
    Nat.card ((H) →ₐ[k] L) = ({z | eval z (map (algebraMap k L) P) = 0} : Set _).ncard := by
  let I : Ideal (Poly k (u+2)) := Ideal.span {P}
  let q := Ideal.Quotient.mk I (1 : Poly k (u+2))
  have : IsLocalization.Away q (H) := IsLocalization.away_of_isUnit_of_bijective (H) (show IsUnit q by simp [q]) Function.bijective_id
  let e := (IsLocalization.algEquiv (Submonoid.powers q) (H) (Localization.Away q)).restrictScalars k
  calc
    _ = Nat.card (Localization.Away q →ₐ[k] L) := Nat.card_congr (AlgEquiv.arrowCongr e (.refl : L ≃ₐ[k] L))
    _ = Nat.card (fieldValuedPoints (Spec.algebraMap k (Localization.Away q)) L) := Nat.card_congr Spec.homEquivAlgHom.symm
    _ = _ := hypersurfaceChart_card P L

/-- The full affine coordinate ring of an absolutely irreducible hypersurface
has one leading term with the Lang--Weil square-root error, in every degree. -/
theorem parameterHypersurface_ringCount (irr : Irreducible (geometric P)) :
    ∃ C ≥ (0:ℝ), ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] (m : ℕ), Module.finrank k L = m →
      ‖(Nat.card ((H) →ₐ[k] L) : ℂ) - ((Fintype.card k : ℂ)^(u+1))^m‖ ≤
        C*((Fintype.card k : ℝ)^u * Real.sqrt (Fintype.card k))^m := by
  by_cases deg : 2 ≤ P.totalDegree
  · obtain ⟨C,hC,counts⟩ := hypersurfaceChart_powerError P deg irr
    refine ⟨C,hC,fun L _ _ _ m rank ↦ ?_⟩
    rw [hypersurfaceRing_count]
    simpa only [hypersurfaceChart_card] using counts L m rank
  have nz : P.totalDegree ≠ 0 := by
    intro z
    have c := totalDegree_eq_zero_iff_eq_C.mp z
    rw [geometric,c,map_C] at irr
    exact irr.not_isUnit (IsUnit.map C (isUnit_iff_ne_zero.mpr (fun h ↦ irr.ne_zero (by rw [h,map_zero]))))
  refine ⟨0,le_rfl,fun L _ _ _ m rank ↦ ?_⟩
  let F : TopWeightExtension k := {carrier:=L,embedding:=IsAlgClosed.lift}
  have degL := (topWeight_hypersurfaceGrid P irr F).2.1
  have degreeL : (map (algebraMap k L) P).totalDegree = 1 := degL.trans (by omega)
  rw [hypersurfaceRing_count,linearParameter_count _ degreeL,Module.card_eq_pow_finrank (K:=k),rank]
  simp [←pow_mul,Nat.mul_comm]

end DimensionGrowth
