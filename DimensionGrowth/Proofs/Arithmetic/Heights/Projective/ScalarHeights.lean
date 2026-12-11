/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.TraceMinors
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeBounds

/-! The reverse relative-minima inequality in every rank over any fixed
number field, obtained by rational lattice packing and restriction of scalars. -/

public noncomputable section
open Module Matrix NumberField
open scoped BigOperators

namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

private theorem readCoordinate {n} (x : Vec K n) (q : Fin n × Fin (finrank ℚ K)) :
    (expandFieldCoordinates K n).symm x (finProdFinEquiv q) =
      (fieldIntegralBasis K).repr (x q.1) q.2 := by
  change (fieldIntegralBasis K).equivFun (x (finProdFinEquiv.symm (finProdFinEquiv q)).1)
    (finProdFinEquiv.symm (finProdFinEquiv q)).2 = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- In positive rank the rational Plücker height after restriction of
scalars is bounded by a field- and dimension-dependent constant times
the original *relative* Plücker height (with exponent one). -/
theorem scalarRestriction_height (n r : ℕ) (positive : 0 < r) :
    ∃ C ≥ (1 : ℝ), ∀ U : Submodule K (Vec K n), finrank K U = r →
      planeHeight (scalarRestriction K U) ≤ C * planeHeight U := by
  classical
  let d := finrank ℚ K
  obtain ⟨a, ha, balance⟩ := balancedPluckerBasis K
  obtain ⟨z, hz, C, hC, estimate⟩ := traceCoordinateMinors K n r
  refine ⟨C * a, one_le_mul_of_one_le_of_one_le hC ha, ?_⟩
  intro U hr
  obtain ⟨b, hb⟩ := balance n r positive U ((finBasis K U).reindex (finCongr hr))
  let A := Matrix.of fun i ↦ (b i : Vec K n)
  let H := a * planeHeight U
  have one : 1 ≤ H := one_le_mul_of_one_le_of_one_le ha (Height.one_le_mulHeight _)
  let R := H ^ ((d : ℝ)⁻¹)
  have hR : 0 ≤ R := Real.rpow_nonneg (zero_le_one.trans one) _
  have power : R ^ d = H := Real.rpow_inv_natCast_pow (zero_le_one.trans one) finrank_pos.ne'
  have hA (f) : IsIntegral ℤ (rowMinor A f) ∧ ∀ v : InfinitePlace K, v (rowMinor A f) ≤ R :=
    ⟨(hb f).1, fun v ↦ le_of_pow_le_pow_left₀ (n := d) finrank_pos.ne' hR ((hb f).2 v |>.trans_eq power.symm)⟩
  let V := scalarRestriction K U
  let e := (expandFieldCoordinates K n).ofSubmodule' (U.restrictScalars ℚ)
  let bt := ((fieldIntegralBasis K).smulTower b).reindex (Equiv.prodComm (Fin d) (Fin r))
  let B : Basis (Fin r × Fin d) ℚ V := bt.map e.symm
  let X := Matrix.of fun p ↦ (B p : Vec ℚ (n * d))
  have entry (p : Fin r × Fin d) (q : Fin n × Fin d) :
      X p (finProdFinEquiv q) = traceCoordinateMatrix K A p q := by
    change (B p).val (finProdFinEquiv q) = _
    rw [show B p = e.symm (bt p) from Basis.map_apply ..]
    change (expandFieldCoordinates K n).symm (bt p : Vec K n) (finProdFinEquiv q) = _
    rw [readCoordinate, show bt p = fieldIntegralBasis K p.2 • b p.1 from by
      simp [bt, Basis.smulTower_apply]]
    rfl
  let minor := rowMinor X
  have idMinor (c : Fin r × Fin d → Fin (n * d)) :
      minor c = rowMinor (traceCoordinateMatrix K A) (fun i ↦ finProdFinEquiv.symm (c i)) := by
    apply congrArg Matrix.det
    ext i j
    change X i (c j) = traceCoordinateMatrix K A i (finProdFinEquiv.symm (c j))
    simpa only [Equiv.apply_symm_apply] using entry i (finProdFinEquiv.symm (c j))
  have bound (c : Fin r × Fin d → Fin (n * d)) :
      IsIntegral ℤ ((z * minor c : ℚ) : ℂ) ∧ ‖((z * minor c : ℚ) : ℂ)‖ ≤ C * H := by
    rw [idMinor]
    have h := estimate A R hR hA (fun i ↦ finProdFinEquiv.symm (c i))
    exact ⟨h.1, h.2.trans_eq (congrArg (C * ·) power)⟩
  calc
    _ = Height.mulHeight minor := planeHeight_eq_basisMinors V B
    _ = Height.mulHeight (z • minor) := (Height.mulHeight_smul_eq_mulHeight _ hz).symm
    _ ≤ C * H := rationalHeight_le_of_integral_complex (z • minor)
      (one_le_mul_of_one_le_of_one_le hC one) bound
    _ = _ := (mul_assoc ..).symm

/-- Uniform reverse product bound in the original relative integral box.
The constant is chosen before the subspace, across all ranks. -/
theorem minimaProduct_le_planeHeight (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ U : Submodule K (Vec K n),
      (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤ C * planeHeight U := by
  classical
  let N := n * finrank ℚ K
  let D := (8 : ℝ) ^ N * (N + 1 : ℝ) ^ N
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨c, hc, transfer⟩ := scalarRestriction_minima K n
  have each (r : ℕ) : ∃ a ≥ (0 : ℝ), ∀ U : Submodule K (Vec K n), finrank K U = r →
      (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤ a * planeHeight U := by
    rcases Nat.eq_zero_or_pos r with rfl | pos
    · refine ⟨1, zero_le_one, fun U dim ↦ ?_⟩
      rw [dim, Fin.prod_univ_zero, one_mul]
      exact Height.one_le_mulHeight _
    obtain ⟨A, hA, heights⟩ := scalarRestriction_height K n r pos
    refine ⟨c * (D * A), mul_nonneg (zero_le_one.trans hc) (mul_nonneg hD (zero_le_one.trans hA)), ?_⟩
    intro U dim
    let V := scalarRestriction K U
    calc
      _ ≤ c * ∏ i : Fin (finrank ℚ V), relMinimum V (i.val + 1) := transfer U
      _ ≤ c * (D * planeHeight V) := mul_le_mul_of_nonneg_left
        (rationalPlane_minimaProduct N V) (zero_le_one.trans hc)
      _ ≤ c * (D * (A * planeHeight U)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (heights U dim) hD) (zero_le_one.trans hc)
      _ = _ := by ring
  choose a ha h using each
  refine ⟨∑ r ∈ Finset.range (n + 1), a r, Finset.sum_nonneg (fun r _ ↦ ha r), ?_⟩
  intro U
  have hr : finrank K U ≤ n := (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun K)
  exact (h _ U rfl).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun r _ ↦ ha r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) (Height.mulHeight_pos _).le)

/-- Both Plücker inequalities and the uniform translated box count for
every K-subspace, including the zero subspace and the entire space. -/
theorem latticeMinima : Claim.latticeMinima :=
  latticeMinima_of_reverse_bound fun K _ _ n ↦ by
    obtain ⟨C, _, h⟩ := minimaProduct_le_planeHeight K n
    exact ⟨C, h⟩

end DimensionGrowth
