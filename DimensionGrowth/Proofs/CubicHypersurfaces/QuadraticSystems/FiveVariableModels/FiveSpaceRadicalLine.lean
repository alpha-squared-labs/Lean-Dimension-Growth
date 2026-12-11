/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalVertex
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import Mathlib.Algebra.MvPolynomial.Funext

/-! An original-space singular direction modulo the full vertex yields
a coordinate-linear quotient without changing the prescribed minimum
rows on its base. -/

public noncomputable section
open Module MvPolynomial Submodule
namespace DimensionGrowth

/-- Keep all the rows of Q. Append one row of L that detects its
one-dimensional kernel quotient. Singularity along that direction
makes the resulting cubic linear in the appended coordinate. -/
theorem singularLineQuotientFrame {k : Type} [Field k] [CharZero k] {n m : ℕ} {F : Poly k n}
    {G : Poly k (m+1)} (hom : F.IsHomogeneous 3) (rank : effective F=m+1)
    (L : Vec k n →ₗ[k] Vec k (m+1)) (ontoL : Function.Surjective L)
    (values : ∀ x, eval x F = eval (L x) G) (Q : Vec k n →ₗ[k] Vec k m) (ontoQ : Function.Surjective Q)
    (sub : L.ker ≤ Q.ker) (sing : (Q.ker : Set _) ⊆ singularCone F) :
    ∃ (i : Fin (m+1)) (P : Poly k (m+1)) (M : Vec k n →ₗ[k] Vec k (m+1)),
      Function.Surjective M ∧ (∀ x, eval x F = eval (M x) P) ∧ P.degreeOf 0 = 1 ∧
      M.ker = L.ker ∧ ∀ x, M x = Fin.cons (L x i) (Q x) := by
  classical
  have dimL := L.finrank_range_add_finrank_ker
  have dimQ := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ontoL,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimL
  rw [LinearMap.range_eq_top.mpr ontoQ,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimQ
  obtain ⟨u,hu,out⟩ := Set.not_subset.mp (show ¬Q.ker ≤ L.ker from fun h ↦ by
    have := Submodule.finrank_mono h; omega)
  obtain ⟨i,hit⟩ : ∃ i, L u i ≠ 0 := Function.ne_iff.mp (show L u ≠ 0 from out)
  let f := (LinearMap.proj i).comp L
  let v := (f u)⁻¹ • u
  have inQ : v ∈ Q.ker := Q.ker.smul_mem _ hu
  have unit : f v = 1 := by
    rw [show v = _ from rfl,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ (show f u ≠ 0 from hit)
  obtain ⟨J₀,inv⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ontoQ)
  let J := J₀ - (f.comp J₀).smulRight v
  have right (z) : Q (J z) = z := by
    change Q (J₀ z - f (J₀ z) • v) = z
    rw [map_sub,map_smul,LinearMap.mem_ker.mp inQ,smul_zero,sub_zero]
    exact DFunLike.congr_fun inv z
  have orth (z) : f (J z) = 0 := by
    change f (J₀ z - f (J₀ z) • v) = 0
    rw [map_sub,map_smul,unit,smul_eq_mul,mul_one,sub_self]
  let M : Vec k n →ₗ[k] Vec k (m+1) := LinearMap.pi (Fin.cons f (fun j : Fin m ↦ (LinearMap.proj j).comp Q))
  have coord (x) : M x = Fin.cons (f x) (Q x) := by
    funext j; cases j using Fin.cases <;> simp [M]
  have lifted (z : Vec k m) (t : k) : M (J z+t • v) = Fin.cons t z := by
    rw [coord,map_add f,map_add Q,f.map_smul t v,Q.map_smul t v,orth,right,unit,LinearMap.mem_ker.mp inQ]
    simp
  have onto : Function.Surjective M := fun w ↦ ⟨_,(lifted (Fin.tail w) (w 0)).trans (Fin.cons_self_tail _)⟩
  have ker : M.ker = L.ker := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · intro x hx
      rw [LinearMap.mem_ker,coord]
      have first : f x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
      rw [first,LinearMap.mem_ker.mp (sub hx)]
      ext j; cases j using Fin.cases <;> simp
    · have dimM := M.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimM
      omega
  let C₀ := linearPullback J F
  let C₁ := linearPullback J (polar F v)
  let P := rename Fin.succ C₀ + rename Fin.succ C₁ * X 0
  have model (x) : eval x F = eval (M x) P := by
    let z := Q x
    let t := f x
    let b := J z+t • v
    have same : M b = M x := (lifted z t).trans (coord x).symm
    have eq : L b = L x := by
      apply sub_eq_zero.mp
      rw [← map_sub,← LinearMap.mem_ker,← ker,LinearMap.mem_ker,map_sub,same,sub_self]
    have vs := sing (Q.ker.smul_mem t inQ)
    have hv : gradientAt F (t • v) = 0 := funext vs.2
    have linear := cubic_add_polars hom (J z) (t • v)
    rw [vs.1,add_zero,eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,hv] at linear
    change eval b F = _ + (t • v) ⬝ᵥ gradientAt F (J z) + (J z) ⬝ᵥ 0 at linear
    rw [dotProduct_zero,add_zero,smul_dotProduct,smul_eq_mul] at linear
    have tail : M x ∘ Fin.succ = z := by rw [coord]; rfl
    have head : M x 0 = t := by rw [coord]; rfl
    calc
      eval x F = eval b F := (values x).trans (eq ▸ (values b).symm)
      _ = _ := by
        rw [linear,show P = _ from rfl,map_add,map_mul,eval_rename,eval_rename,eval_X,head,tail,
          show C₀ = _ from rfl,show C₁ = _ from rfl,eval_linearPullback,eval_linearPullback,eval_polar_eq_dot_gradient]
        exact congrArg (eval (J z) F + ·) (mul_comm ..)
  have miss (g : Poly k m) : (rename Fin.succ g).degreeOf 0 = 0 := by
    by_contra h
    obtain ⟨j,_,eq⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
    exact j.succ_ne_zero eq
  have deg : P.degreeOf 0 ≤ 1 := (degreeOf_add_le ..).trans
    (max_le (by rw [miss]; decide) ((degreeOf_mul_X_self ..).trans (by rw [miss])))
  have active := effective_degreeOf_pos ((surjectiveQuotient_effective M onto model).symm.trans rank) 0
  exact ⟨i,P,M,onto,model,by omega,ker,coord⟩

end DimensionGrowth
