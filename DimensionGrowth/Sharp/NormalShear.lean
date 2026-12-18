/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.UnequalGrid
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
public import DimensionGrowth.Sharp.BoundedNormals
public import DimensionGrowth.Sharp.AxisCertificate
import Mathlib.Tactic

/-! Exact endpoint. Adapted from GrassmannFrames. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane


variable {K : Type} [Field K] [NumberField K] {n m D : ℕ}

set_option maxHeartbeats 700000 in
theorem dropFirst (K : Type) [Field K] [NumberField K] (m n D : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ (v : Fin (m+1) → Vec K n) (R : Fin (m+1) → ℝ),
      LinearIndependent K v → Monotone R → (∀ i, 1 ≤ R i ∧ v i ∈ integralBox K n (R i)) →
      ∀ (z : Vec K n) (t : Fin (m+1) → Fin (D+2)), (t 0).val ≠ 0 →
      (∀ i, v i ⬝ᵥ z = ((t i).val:K)) →
      ∃ W : Submodule K (Vec K n), finrank K W + m = n ∧ z ∈ W ∧
        (∀ x, (∀ i, v i ⬝ᵥ x = 0) → x ∈ W) ∧ planeHeight W ≤ A*∏ i : Fin m, R i.succ := by
  obtain ⟨c,hc,kernel⟩ := commonKernel_height_le_widths K n
  let k := finrank ℚ K
  let X := ((D+2:ℕ):ℝ)^k
  have xp : 1 ≤ X := one_le_pow₀ (by push_cast; linarith)
  let A := 2^k*X
  have ap : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) xp
  refine ⟨c*A^m,one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ ap),?_⟩
  intro v R ind mono fits z t tn val
  let a (i) : K := (t i).val
  have nz : a 0 ≠ 0 := Nat.cast_ne_zero.mpr tn
  let w (i : Fin m) := a 0 • v i.succ - a i.succ • v 0
  have free : LinearIndependent K w := by
    let b : Fin (m+1) → K := Fin.cons (0:K) (fun i : Fin m ↦ -(a i.succ)/a 0)
    let u (i) := v i + b i • v 0
    have li : LinearIndependent K u :=
      (linearIndependent_add_smul_iff (c:=b) (i:=0) (by simp [b])).mpr ind
    let q := fun _ : Fin m ↦ Units.mk0 _ nz
    have eq : w = q • (u ∘ Fin.succ) := by
      funext i
      change w i = a 0 • (v i.succ + b i.succ • v 0)
      rw [smul_add,smul_smul,show b i.succ = -(a i.succ)/a 0 by simp [b],
        mul_div_cancel₀ _ nz,neg_smul,← sub_eq_add_neg]
    rw [eq]
    exact (li.comp Fin.succ (Fin.succ_injective m)).units_smul q
  let N := Matrix.of w
  let W := N.mulVecLin.ker
  have dim : finrank K W + m = n := by
    have eq := N.mulVecLin.finrank_range_add_finrank_ker
    have onto : Function.Surjective N.mulVecLin := free.mulVec_surjective
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at eq
    exact (Nat.add_comm ..).trans eq
  refine ⟨W,dim,?_,?_,?_⟩
  · apply LinearMap.mem_ker.mpr
    funext i
    change w i ⬝ᵥ z = 0
    simp [w,sub_dotProduct,smul_dotProduct,val,a,mul_comm]
  · intro x hx
    apply LinearMap.mem_ker.mpr
    funext i
    change w i ⬝ᵥ x = 0
    simp [w,sub_dotProduct,smul_dotProduct,hx]
  have scale (u i j) : integralWidth (a u*v i j) (X*R i) := by
    refine ⟨(isIntegral_natCast _).mul ((fits i).2.1 j), fun p ↦ ?_⟩
    rw [map_mul,mul_pow,show a u = _ from rfl,p.map_natCast]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (t u).isLt.le) _)
      ((fits i).2.2 _ p) (pow_nonneg (apply_nonneg ..) _) (zero_le_one.trans xp)
  have fit (i : Fin m) (j) : integralWidth (w i j) (A*R i.succ) := by
    have lo := scale i.succ 0 j
    have neg : integralWidth (-(a i.succ*v 0 j)) (X*R i.succ) :=
      ⟨lo.1.neg,fun p ↦ by
        rw [show p (-(a i.succ*v 0 j)) = p (a i.succ*v 0 j) from p.val.map_neg _]
        exact (lo.2 p).trans (mul_le_mul_of_nonneg_left (mono (Fin.zero_le _)) (zero_le_one.trans xp))⟩
    have add := integralWidth_add_same (mul_nonneg (zero_le_one.trans xp)
      (zero_le_one.trans (fits i.succ).1)) (scale 0 i.succ j) neg
    simpa only [A,w,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg,mul_assoc,k] using add
  have h := kernel m w (fun i ↦ A*R i.succ) free (fun i ↦
    ⟨fun j ↦ (fit i j).1,fun j ↦ (fit i j).2⟩)
  simpa only [Finset.prod_mul_distrib,Fin.prod_const,← mul_assoc] using h

end DimensionGrowth.SharpPlane
