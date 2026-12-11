/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Defs

/-! The six-output model of the endpoint incidence estimates for quadratic outputs. A change in
the six tangent coordinates puts any independent system into the complete ternary quadrics over
its own field. A linear shear removes the residual cubic. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

def sixTernarySquare {R : Type*} [CommRing R] (x : Vec R 3) : Vec R 6 :=
  ![x 0*x 0, x 0*x 1, x 0*x 2, x 1*x 1, x 1*x 2, x 2*x 2]

private theorem square_eval {k : Type} [Field k] (x : Vec k 3) (i : Fin 6) :
    eval x (sixTernarySquare (X : Fin 3 → Poly k 3) i) = sixTernarySquare x i := by
  fin_cases i <;> simp [sixTernarySquare]

private def squareNormalForms (k : Type) [Field k] : NormalForms k 3 6 where
  outputs := sixTernarySquare X
  quadratic i := by
    fin_cases i <;> exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  independent := by
    apply Fintype.linearIndependent_iff.mpr
    intro c zero i
    have atPoint (x : Vec k 3) : ∑ j, c j*sixTernarySquare x j = 0 := by
      simpa only [Fintype.linearCombination_apply,smul_eq_C_mul,map_sum,map_mul,eval_C,square_eval,map_zero]
        using congrArg (eval x) zero
    have a := atPoint ![1,0,0]
    have b := atPoint ![0,1,0]
    have d := atPoint ![0,0,1]
    have ab := atPoint ![1,1,0]
    have ad := atPoint ![1,0,1]
    have bd := atPoint ![0,1,1]
    simp [sixTernarySquare,Fin.sum_univ_succ] at a b d ab ad bd
    fin_cases i <;> simp_all
  residual := 0
  cubic := isHomogeneous_zero _ _ _

private def sixQuadricsEquiv {k : Type} [Field k] (M : NormalForms k 3 6) :
    Vec k 6 ≃ₗ[k] homogeneousSubmodule (Fin 3) k 2 :=
  LinearEquiv.ofBijective (ternaryCombination M) ⟨ternaryCombination_injective M,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_fin_fun k).trans planeQuadrics_rank.symm)).mp (ternaryCombination_injective M)⟩

private theorem combination_eval {k : Type} [Field k] (M : NormalForms k 3 6) (a : Vec k 6) (x : Vec k 3) :
    eval x (sixQuadricsEquiv M a).val = dot a (M.mapValue x) := by
  change eval x (Fintype.linearCombination k M.outputs a) = _
  simp only [Fintype.linearCombination_apply,smul_eq_C_mul,map_sum,map_mul,eval_C,dot,NormalForms.mapValue]

/-- A single invertible output transformation takes the actual six
quadrics to the six coordinate products. It works over finite fields too. -/
theorem sixTernary_outputCoordinates {k : Type} [Field k] (M : NormalForms k 3 6) :
    ∃ T : Vec k 6 ≃ₗ[k] Vec k 6, ∀ x, T (M.mapValue x) = sixTernarySquare x := by
  let S := squareNormalForms k
  let A := (sixQuadricsEquiv S).trans (sixQuadricsEquiv M).symm
  let pair := dotProductEquiv k (Fin 6)
  let T := (pair.trans A.dualMap).trans pair.symm
  have paired (a : Vec k 6) (x : Vec k 3) : dot (A a) (M.mapValue x) = dot a (sixTernarySquare x) := by
    rw [←combination_eval]
    have eq : sixQuadricsEquiv M (A a) = sixQuadricsEquiv S a := (sixQuadricsEquiv M).apply_symm_apply _
    rw [eq,combination_eval]
    exact congrArg (dot a) (funext (square_eval x))
  refine ⟨T,fun x ↦ pair.injective ?_⟩
  apply LinearMap.ext
  intro a
  change pair (pair.symm (A.dualMap (pair (M.mapValue x)))) a = _
  rw [pair.apply_symm_apply,LinearEquiv.dualMap_apply]
  exact (dotProduct_comm ..).trans ((paired a x).trans (dotProduct_comm ..))

/-- Euler's identity expresses the pure ternary cubic by a tangent
coordinate shift defined over the field of the original presentation. -/
theorem sixTernary_absorbCubic {k : Type} [Field k] [NeZero (3:k)] (M : NormalForms k 3 6) :
    ∃ L : Vec k 3 →ₗ[k] Vec k 6, ∀ x, eval x M.residual = dot (L x) (M.mapValue x) := by
  let q (i : Fin 3) : homogeneousSubmodule (Fin 3) k 2 := ⟨pderiv i M.residual,M.cubic.pderiv⟩
  let v (i : Fin 3) := (sixQuadricsEquiv M).symm (q i)
  let L := ∑ i : Fin 3, (LinearMap.proj i : Vec k 3 →ₗ[k] k).smulRight ((3:k)⁻¹ • v i)
  refine ⟨L,?_⟩
  intro x
  have values (i : Fin 3) : dot (v i) (M.mapValue x) = eval x (pderiv i M.residual) := by
    rw [←combination_eval,show sixQuadricsEquiv M (v i)=q i from (sixQuadricsEquiv M).apply_symm_apply _]
  have euler : ∑ i, x i * eval x (pderiv i M.residual) = 3*eval x M.residual := by
    simpa [nsmul_eq_mul] using congrArg (eval x) M.cubic.sum_X_mul_pderiv
  change eval x M.residual = L x ⬝ᵥ M.mapValue x
  simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    sum_dotProduct,smul_dotProduct,smul_eq_mul]
  have form (i : Fin 3) : v i ⬝ᵥ M.mapValue x = _ := values i
  simp_rw [form,←mul_assoc,mul_comm (x _) (3:k)⁻¹,mul_assoc]
  rw [←Finset.mul_sum,euler,inv_mul_cancel_left₀ (NeZero.ne (3:k))]

/-- The pure symmetric-square cubic is obtained by a surjective
linear substitution even if the original ambient space has a vertex. -/
theorem sixTernary_squarePresentation {k : Type} [Field k] [NeZero (3:k)] {n : ℕ}
    {F : Poly k n} (M : NormalForms k 3 6) (model : M.hasModel F) :
    presents F (fun z : Vec k 6 × Vec k 3 ↦ dot z.1 (sixTernarySquare z.2)) := by
  obtain ⟨J,surj,values⟩ := model
  obtain ⟨T,outputs⟩ := sixTernary_outputCoordinates M
  obtain ⟨L,shift⟩ := sixTernary_absorbCubic M
  let pair := dotProductEquiv k (Fin 6)
  let D := (pair.trans T.symm.dualMap).trans pair.symm
  have action (a y : Vec k 6) : dot (D a) (T y) = dot a y := by
    change pair (pair.symm (T.symm.dualMap (pair a))) (T y) = _
    rw [pair.apply_symm_apply,LinearEquiv.dualMap_apply,T.symm_apply_apply]
    rfl
  let B := LinearMap.fst k (Vec k 6) (Vec k 3)
  let P := LinearMap.snd k (Vec k 6) (Vec k 3)
  let U := (D.toLinearMap.comp (B+L.comp P)).prod P
  refine ⟨U.comp J,?_,?_⟩
  · rintro ⟨a,x⟩
    obtain ⟨w,hw⟩ := surj (D.symm a-L x,x)
    refine ⟨w,?_⟩
    rw [LinearMap.comp_apply,hw]
    change (D (D.symm a-L x+L x),x)=(a,x)
    rw [sub_add_cancel,D.apply_symm_apply]
  intro w
  rw [values]
  change dot (J w).1 (M.mapValue (J w).2) + eval (J w).2 M.residual =
    dot (D ((J w).1+L (J w).2)) (sixTernarySquare (J w).2)
  rw [←outputs,action,shift]
  exact (add_dotProduct ..).symm

end DimensionGrowth
