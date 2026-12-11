/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagLocal
import all Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.Height.NumberField

/-! A field-uniform height bound for the transverse border, obtained by
multiplication of the local Grassmann estimates. -/

public noncomputable section
open Matrix Height AdmissibleAbsValues
namespace DimensionGrowth

/-- A cost of c at each archimedean place and one at the remaining
places contributes exactly the total archimedean weight to the exponent. -/
theorem height_of_placeBounds {L ι κ : Type} [Field L] [AdmissibleAbsValues L]
    [Finite ι] [Finite κ] (x : ι → L) {z : κ → L} (nz : z ≠ 0) {C : ℝ} (unit : 1 ≤ C)
    (arch : ∀ (v : AbsoluteValue L ℝ) i, v (x i) ≤ C*(⨆ j, v (z j)))
    (finite : ∀ (v : AbsoluteValue L ℝ), IsNonarchimedean v → ∀ i, v (x i) ≤ ⨆ j, v (z j)) :
    mulHeight x ≤ C^totalWeight L * mulHeight z := by
  classical
  rcases eq_or_ne x 0 with rfl | nx
  · simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ unit) (one_le_mulHeight z)
  let _ : Nonempty ι := (Function.ne_iff.mp nx).nonempty
  rw [mulHeight_eq nx,mulHeight_eq nz,← mul_assoc]
  apply mul_le_mul _ _ (finprod_nonneg (fun v : nonarchAbsVal (K := L) ↦ Real.iSup_nonneg_of_nonnegHomClass v.val x))
    (mul_nonneg (pow_nonneg (zero_le_one.trans unit) _) (Multiset.prod_map_nonneg
      (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v z)))
  · rw [← Multiset.prod_replicate,totalWeight,← Multiset.map_const',← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ ciSup_le (arch v)
  · exact finprod_le_finprod₀ (by fun_prop (disch := assumption))
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _) (by fun_prop (disch := assumption))
      (fun v ↦ ciSup_le (finite v.val (isNonarchimedean _ v.prop)))

/-- The full tuple of bordered minors is quadratically homogeneous in the
Plücker coordinates and has transverse weight R in the matrix entries. -/
theorem geometricFlag_borderHeight {L ι : Type} [Field L] [NumberField L] [Finite ι] {s R n : ℕ}
    (W : Matrix (Fin s) (Fin n) L) (nw : rowMinor W ≠ 0)
    (M : ι → Matrix (Fin n) (Fin n) L)
    (nt : (fun t : ι × Fin n × Fin n ↦ M t.1 t.2.1 t.2.2) ≠ 0) :
    mulHeight (fun t : ((Fin s ⊕ Fin R) → Fin n) × ι ↦
      (fromBlocks 0 (W.submatrix id t.1) (W.submatrix id t.1)ᵀ ((M t.2).submatrix t.1 t.1)).det) ≤
      ((s+(s+R)).factorial:ℝ)^Module.finrank ℚ L * mulHeight (rowMinor W)^2 *
        mulHeight (fun t : ι × Fin n × Fin n ↦ M t.1 t.2.1 t.2.2)^R := by
  classical
  let m := rowMinor W
  let e (t : ι × Fin n × Fin n) := M t.1 t.2.1 t.2.2
  let z (a : (Fin s → Fin n) × (ι × Fin n × Fin n)) := (m^2) a.1 * (e^R) a.2
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nw
  obtain ⟨t,ne⟩ := Function.ne_iff.mp nt
  let _ : Nonempty (Fin s → Fin n) := ⟨j⟩
  let _ : Nonempty (ι × Fin n × Fin n) := ⟨t⟩
  have nm2 : m^2 ≠ 0 := fun eq ↦ pow_ne_zero 2 nj (congrFun eq j)
  have neR : e^R ≠ 0 := fun eq ↦ pow_ne_zero R ne (congrFun eq t)
  have nz : z ≠ 0 := fun eq ↦ mul_ne_zero (pow_ne_zero 2 nj) (pow_ne_zero R ne) (congrFun eq (j,t))
  have zh : mulHeight z = mulHeight m^2 * mulHeight e^R := by
    rw [show z = _ from rfl,mulHeight_fun_mul_eq nm2 neR,mulHeight_pow,mulHeight_pow]
  let c : ℝ := (s+(s+R)).factorial
  let b (a : ((Fin s ⊕ Fin R) → Fin n) × ι) :=
    (fromBlocks 0 (W.submatrix id a.1) (W.submatrix id a.1)ᵀ ((M a.2).submatrix a.1 a.1)).det
  have bounds (v : AbsoluteValue L ℝ) (a) :
      v (b a) ≤ c*(⨆ j, v (z j)) ∧ (IsNonarchimedean v → v (b a) ≤ ⨆ j, v (z j)) := by
    obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ v (m k))
    obtain ⟨l,hl⟩ := exists_eq_ciSup_of_finite (f := fun l ↦ v (e l))
    have pos : 0 < ⨆ l, v (e l) := (v.pos ne).trans_le (Finite.le_ciSup (fun i ↦ v (e i)) t)
    have key : (⨆ k, v (m k))^2 * (⨆ l, v (e l))^R ≤ ⨆ j, v (z j) := by
      rw [← hk,← hl]
      exact (show v (m k)^2 * v (e l)^R = v (z (k,l)) by simp [z]).le.trans
        (Finite.le_ciSup (fun j ↦ v (z j)) (k,l))
    have h := geometricFlag_localBorder (s := s) (R := R) v W nw (M a.2) pos
      (fun i l ↦ Finite.le_ciSup (fun h ↦ v (e h)) (a.2,i,l)) a.1
    exact ⟨h.1.trans ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _))),
      fun hn ↦ (h.2 hn).trans key⟩
  have glob := height_of_placeBounds b nz (C := c) (by dsimp [c]; exact_mod_cast Nat.factorial_pos _)
    (fun v a ↦ (bounds v a).1) (fun v hn a ↦ (bounds v a).2 hn)
  rw [NumberField.totalWeight_eq_finrank,zh,← mul_assoc] at glob
  exact glob

end DimensionGrowth
