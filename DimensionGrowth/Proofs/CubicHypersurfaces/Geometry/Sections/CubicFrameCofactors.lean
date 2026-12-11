/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalFrame
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Integral lifts of the coordinate directions through a frame of
linear forms. For each maximal minor its adjugate gives a lift even when
the minor vanishes. The bound for column i omits row i of the frame. -/

@[expose] public noncomputable section
open Matrix Module NumberField MvPolynomial
namespace DimensionGrowth

def cofactorWidth {s : ℕ} (L : Fin s → ℝ) (i : Fin s) : ℝ := ∏ j ∈ Finset.univ.erase i, L j

theorem cofactorWidth_mul {s : ℕ} (L : Fin s → ℝ) (i : Fin s) :
    cofactorWidth L i * L i = ∏ j, L j := Finset.prod_erase_mul _ _ (Finset.mem_univ i)

def frameCofactorLift {k : Type*} [Field k] {n s : ℕ} (A : Matrix (Fin s) (Fin n) k)
    (c : Fin s → Fin n) (i : Fin s) : Vec k n :=
  ∑ t, (A.submatrix id c).adjugate t i • Pi.single (c t) 1

theorem frameCofactorLift_image {k : Type*} [Field k] {n s : ℕ} (A : Matrix (Fin s) (Fin n) k)
    (c : Fin s → Fin n) (i : Fin s) :
    A.mulVecLin (frameCofactorLift A c i) = rowMinor A c • Pi.single i 1 := by
  classical
  let N := A.submatrix id c
  funext r
  have eq := congrArg (fun M : Matrix (Fin s) (Fin s) k ↦ M r i) N.mul_adjugate
  change (N * N.adjugate) r i = (N.det • (1 : Matrix (Fin s) (Fin s) k)) r i at eq
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at eq
  simp only [frameCofactorLift,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mulVecLin_apply,mulVec_single_one,col_apply]
  by_cases h : r = i
  · subst r
    simpa [rowMinor,N,mul_comm] using eq
  · simpa [rowMinor,N,h,Ne.symm h,mul_comm,Pi.single_eq_of_ne h] using eq

/-- The bound for the lift of axis i omits the width of row i. It also
holds for singular minors and repeated column choices. -/
theorem frameCofactorLift_exceptRow {K : Type} [Field K] [NumberField K] {n s : ℕ}
    (A : Matrix (Fin s) (Fin n) K) (L : Fin s → ℝ) (unit : ∀ i, 1 ≤ L i)
    (c : Fin s → Fin n) (i : Fin s) (box : ∀ j, j ≠ i → A.row j ∈ integralBox K n (L j)) :
    frameCofactorLift A c i ∈ integralBox K n (((s*s.factorial:ℕ):ℝ)^finrank ℚ K*cofactorWidth L i) := by
  classical
  let d := finrank ℚ K
  let N := A.submatrix id c
  let V := Function.update L i 1
  have nonneg (j) : 0 ≤ V j := by
    by_cases eq : j = i
    · simp [V,eq]
    · simpa [V,eq] using zero_le_one.trans (unit j)
  have product : (∏ j, V j) = cofactorWidth L i := by
    simp [V,Finset.prod_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase,cofactorWidth]
  have cofactor (t) : integralWidth (N.adjugate t i) ((s.factorial:ℝ)^d * cofactorWidth L i) := by
    rw [adjugate_apply]
    have bound := integralDet_rowWidths (N.updateRow i (Pi.single t 1)) V nonneg (by
      intro j h
      by_cases e : j = i
      · subst j
        by_cases th : t = h <;>
          simp [V,th,integralWidth,isIntegral_one,isIntegral_zero,zero_pow finrank_pos.ne']
      · simpa only [V,N,updateRow_ne e,Function.update_of_ne e,submatrix_apply,id_eq] using
          (show integralWidth (A j (c h)) (L j) from ⟨(box j e).1 _,(box j e).2 _⟩))
    simpa only [Fintype.card_fin,product] using bound
  let S := (s.factorial:ℝ)^d * cofactorWidth L i
  have nS : 0 ≤ S := mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (unit j))
  have hous (t) := houseBound_of_relativeWidth nS (cofactor t)
  have coord (j : Fin n) : integralWidth ((frameCofactorLift A c i) j) (((s*s.factorial:ℕ):ℝ)^d*cofactorWidth L i) := by
    let R := S^((d:ℝ)⁻¹)
    have bnd (t : Fin s) : HouseBound (N.adjugate t i * (Pi.single (c t) 1 : Vec K n) j) R := by
      by_cases e : j = c t
      · simpa [e] using hous t
      · simp [Pi.single_eq_of_ne e,HouseBound,R,Real.rpow_nonneg nS,isIntegral_zero]
    have total := (HouseBound.sum_const Finset.univ (fun t _ ↦ bnd t)).relativeWidth
    have eq : (((Finset.univ : Finset (Fin s)).card : ℝ)*R)^d = ((s*s.factorial:ℕ):ℝ)^d*cofactorWidth L i := by
      dsimp only [R]
      rw [Finset.card_univ,Fintype.card_fin,mul_pow,
        Real.rpow_inv_natCast_pow nS (show d ≠ 0 from finrank_pos.ne')]
      dsimp only [S]
      rw [Nat.cast_mul, mul_pow, mul_assoc]
    rw [eq] at total
    simpa only [frameCofactorLift,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,N] using total
  exact ⟨fun j ↦ (coord j).1,fun j ↦ (coord j).2⟩

theorem frameCofactorLift_relativeBox {K : Type} [Field K] [NumberField K] {n s : ℕ}
    (A : Matrix (Fin s) (Fin n) K) (L : Fin s → ℝ) (unit : ∀ i, 1 ≤ L i)
    (box : ∀ i, A.row i ∈ integralBox K n (L i)) (c : Fin s → Fin n) (i : Fin s) :
    frameCofactorLift A c i ∈ integralBox K n (((s*s.factorial:ℕ):ℝ)^finrank ℚ K*cofactorWidth L i) :=
  frameCofactorLift_exceptRow A L unit c i (fun j _ ↦ box j)

theorem frameCofactorLift_box {K : Type} [Field K] [NumberField K] {n : ℕ}
    (A : Matrix (Fin 3) (Fin n) K) (L : Fin 3 → ℝ) (unit : ∀ i, 1 ≤ L i)
    (box : ∀ i, A.row i ∈ integralBox K n (L i)) (c : Fin 3 → Fin n) (i : Fin 3) :
    frameCofactorLift A c i ∈ integralBox K n (18^(finrank ℚ K)*cofactorWidth L i) := by
  simpa only [show 3 * Nat.factorial 3 = 18 from rfl, Nat.cast_ofNat] using
    frameCofactorLift_relativeBox A L unit box c i

end DimensionGrowth
