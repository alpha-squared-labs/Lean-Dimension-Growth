/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightMatrixEndomorphisms
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ContragredientTraceConj
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CharpolyTracePowers

/-! The Frobenius polynomial and the traces of all powers on End(V),
including multiplicities when Frobenius is not semisimple. -/
public noncomputable section
open Matrix Polynomial Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E G : Type*} [Field E] [Group G] {r : ℕ} (ρ : G →* GL (Fin r) E) (ι : E →+* ℂ) (g : G)
local notation "τ" => kroneckerRepresentation (contragredient ρ) ρ
local notation "A" => (ρ g).val
local notation "P" => (A).charpoly.map ι
local notation "Z" => (P).roots

private theorem endTracePower (m : ℕ) :
    (((τ) g).val ^ m).trace = (((A)⁻¹) ^ m).trace * ((A)^m).trace := by
  rw [← Units.val_pow_eq_pow_val,← map_pow,trace_kroneckerRepresentation,contragredient_val,
    Matrix.trace_transpose, map_pow, ← inv_pow, Units.val_pow_eq_pow_val, Matrix.coe_units_inv,
    Units.val_pow_eq_pow_val]

/-- Product of the two power sums is the sum over ordered pairs of roots
of their quotient to the indicated power. Every root retains its multiplicity. -/
theorem matrixEndomorphism_tracePowers (m : ℕ) :
    ι ((((τ) g).val ^ m).trace) =
      ((Z).map (· ^ m)).sum * ((Z).map (fun z ↦ z⁻¹ ^ m)).sum := by
  rw [endTracePower,map_mul,map_trace_pow_eq_sum_roots ι (A) m,map_trace_inv_pow ι (ρ g).isUnit m,mul_comm]

private theorem sumOverRoots (s : Multiset ℂ) (f : ℂ → ℂ) :
    (s.map f).sum = ∑ i : Fin s.toList.length, f s.toList[i.val] := by
  rw [← Multiset.sum_map_toList,← List.sum_ofFn,List.ofFn_getElem_eq_map s.toList f]

/-- The complete complex Frobenius characteristic polynomial of End(V)
factors over all ordered pairs of the original Frobenius eigenvalues. -/
theorem matrixEndomorphism_charpoly :
    (((τ) g).val.charpoly.map ι) = ∏ a : Fin (Z).toList.length × Fin (Z).toList.length,
      (Polynomial.X - C ((Z).toList[a.1.val] / (Z).toList[a.2.val])) := by
  classical
  let I := Fin (Z).toList.length
  let eigen : I → ℂ := fun i ↦ (Z).toList[i.val]
  let v : I × I → ℂ := fun a ↦ eigen a.1 / eigen a.2
  have card : Fintype.card I = r := by
    rw [Fintype.card_fin,Multiset.length_toList,IsAlgClosed.card_roots_eq_natDegree,natDegree_map,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  change _ = ∏ a, (Polynomial.X - C (v a))
  rw [← Matrix.charpoly_map,← Matrix.charpoly_diagonal]
  refine matrix_charpoly_eq_of_trace_pow_eq _ _ (by simp [Fintype.card_prod,card]) fun m _ ↦ ?_
  rw [← RingHom.mapMatrix_apply,← map_pow,RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,
    matrixEndomorphism_tracePowers ρ ι g, Matrix.diagonal_pow,Matrix.trace_diagonal,
    Fintype.sum_prod_type,sumOverRoots,sumOverRoots,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [v,eigen,div_eq_mul_inv,mul_pow]

/-- If all original complex eigenvalues have the same positive absolute
value, then every End(V) eigenvalue has absolute value one. -/
theorem matrixEndomorphism_root_norm {R : ℝ} (pos : 0 < R)
    (radius : ∀ z, (P).IsRoot z → ‖z‖ = R) {t : ℂ} (ht : (((τ) g).val.charpoly.map ι).IsRoot t) :
    ‖t‖ = 1 := by
  rw [matrixEndomorphism_charpoly, isRoot_prod] at ht
  obtain ⟨a, _, root⟩ := ht
  have h (i : Fin (Z).toList.length) : ‖(Z).toList[i.val]‖ = R :=
    radius _ ((mem_roots'.mp (Multiset.mem_toList.mp (List.getElem_mem ..))).2)
  simp only [IsRoot.def,eval_sub,eval_X,eval_C,sub_eq_zero] at root
  rw [root,norm_div,h,h,div_self pos.ne']

/-- The complex coefficients of the End(V) characteristic polynomial are
real at a pure point, regardless of the original weight. -/
theorem matrixEndomorphism_coeff_real {R : ℝ} (radius : ∀ z, (P).IsRoot z → ‖z‖ = R) (j : ℕ) :
    ι (((τ) g).val.charpoly.coeff j) ∈ Set.range ((↑) : ℝ → ℂ) := by
  rw [← Matrix.charpoly_mulVecLin]
  apply coeff_charpoly_map_mem_range_ofReal_of_trace_pow
  intro m _
  rw [← Matrix.mulVecLin_pow,Matrix.trace_mulVecLin_eq,endTracePower,map_mul]
  let z := ι (((A)^m).trace)
  have dual := map_trace_inv_transpose_pow_of_norm_sq ι (ρ g).isUnit
    (Q := R^2) (fun a ha ↦ by rw [radius a ha]) m
  rw [← Matrix.transpose_pow,Matrix.trace_transpose] at dual
  rw [dual]
  refine ⟨((R^2)^m)⁻¹ * Complex.normSq z, ?_⟩
  rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,← Complex.mul_conj]
  change _ = (((R^2 : ℝ) : ℂ)^m)⁻¹ * (starRingEnd ℂ) z * z
  ring

end DimensionGrowth
