/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima

/-! The boundary ranks of the relative minima theorem and its remaining
small-height basis input in intermediate ranks. -/

public noncomputable section
open Module NumberField
open scoped BigOperators

namespace DimensionGrowth

/-- Rank zero has empty product. In rank one the relative Plücker height
controls a balanced generator of the unique projective direction. -/
theorem minimaProduct_rank_le_one (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1 : ℝ), ∀ (n : ℕ) (U : Submodule K (Vec K n)), finrank K U ≤ 1 →
      (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤ c * planeHeight U := by
  classical
  obtain ⟨c, hc, balance⟩ := balancedIntegralTuple K
  refine ⟨c, hc, ?_⟩
  intro n U hr
  rcases Nat.eq_zero_or_pos (finrank K U) with zero | pos
  · rw [zero, Fin.prod_univ_zero]
    exact one_le_mul_of_one_le_of_one_le hc (Height.one_le_mulHeight _)
  have one : finrank K U = 1 := by omega
  let b := (Module.finBasis K U).reindex (finCongr one)
  let v : Vec K n := b 0
  have hv : v ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
  have height : Height.mulHeight v ≤ planeHeight U := by
    rw [planeHeight_eq_minors U b]
    let minor (cols : Fin 1 → Fin n) := (Matrix.of fun i j ↦ (b i : Vec K n) (cols j)).det
    have eq : minor ∘ (fun j : Fin n ↦ fun _ : Fin 1 ↦ j) = v := by
      funext i
      simp [minor, Matrix.det_unique, v]
    exact eq ▸ Height.mulHeight_comp_le (fun j : Fin n ↦ fun _ : Fin 1 ↦ j) minor
  obtain ⟨s, box⟩ := balance n v hv
  have mem : s • v ∈ integralBoxSpan U (c * Height.mulHeight v) :=
    Submodule.subset_span ⟨U.smul_mem (s : K) (b 0).property, box⟩
  have ne : integralBoxSpan U (c * Height.mulHeight v) ≠ ⊥ :=
    fun eq ↦ smul_ne_zero s.ne_zero hv ((Submodule.mem_bot K).mp (eq ▸ mem))
  have bound := relMinimum_le_of_rank U (mul_nonneg (zero_le_one.trans hc) (Height.mulHeight_pos v).le)
    (Submodule.one_le_finrank_iff.mpr ne)
  rw [one, Fin.prod_univ_one]
  exact bound.trans (mul_le_mul_of_nonneg_left height (zero_le_one.trans hc))

/-- The coordinate vectors span the entire ambient lattice at relative width one. -/
theorem relMinimum_top (K : Type) [Field K] [NumberField K] (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    relMinimum (⊤ : Submodule K (Vec K n)) j = 1 := by
  classical
  let U : Submodule K (Vec K n) := ⊤
  have rank : finrank K U = n := by simp [U]
  have all : integralBoxSpan U 1 = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K (Fin n)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨Submodule.mem_top, fun k ↦ ?_, fun k v ↦ ?_⟩
    · by_cases h : k = i
      · simpa [Pi.basisFun_apply, h] using (isIntegral_one : IsIntegral ℤ (1 : K))
      · simpa [Pi.basisFun_apply, h] using (isIntegral_zero : IsIntegral ℤ (0 : K))
    · by_cases h : k = i <;> simp [Pi.basisFun_apply, h, (finrank_pos (R := ℚ) (M := K)).ne']
  exact le_antisymm (relMinimum_le_of_rank U zero_le_one (by rw [all]; exact hn.trans_eq rank.symm))
    (relMinimum_one_le U hj (hn.trans_eq rank.symm))

/-- For LATT the small-height basis existence is needed only if both
dimension and codimension are at least two. The final constant is uniform
over all ranks of subspaces in the given ambient space. -/
theorem latticeMinima_of_interior_siegel
    (siegel : ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ), 2 ≤ r → r + 2 ≤ n →
      ∃ A ≥ (0 : ℝ), ∀ U : Submodule K (Vec K n), finrank K U = r →
        ∃ z : Fin (finrank K U) → Vec K n, LinearIndependent K z ∧ (∀ i, z i ∈ U) ∧
          (∏ i, Height.mulHeight (z i) ^ ((finrank ℚ K : ℝ)⁻¹)) ≤
            A * TauCeti.height2 (orderedPlaneMinors U)) : Claim.latticeMinima := by
  classical
  apply latticeMinima_of_reverse_bound
  intro K _ _ n
  have each (r : ℕ) : ∃ E ≥ (0 : ℝ), ∀ U : Submodule K (Vec K n), finrank K U = r →
      (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤ E * planeHeight U := by
    by_cases small : r ≤ 1
    · obtain ⟨c, hc, bound⟩ := minimaProduct_rank_le_one K
      exact ⟨c, zero_le_one.trans hc, fun U h ↦ bound n U (h.le.trans small)⟩
    by_cases full : n ≤ r
    · refine ⟨1, zero_le_one, ?_⟩
      intro U h
      have eq : U = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le U) (by rw [Module.finrank_fin_fun, h]; exact full))
      subst U
      rw [one_mul]
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ))
        (fun i _ ↦ zero_le_one.trans (relMinimum_one_le _ (by omega) i.isLt)) ?_).trans ?_
      · intro i _
        exact (relMinimum_top K n (by omega) (by simpa [Module.finrank_fin_fun] using i.isLt)).le
      · rw [Finset.prod_const_one]
        exact Height.one_le_mulHeight _
    by_cases hyp : n = r + 1
    · subst n
      obtain ⟨c, hc, bound⟩ := hyperplaneMinima_le_planeHeight K r
      exact ⟨c, hc.le, bound⟩
    obtain ⟨A, hA, basis⟩ := siegel K n r (by omega) (by omega)
    obtain ⟨c, hc, convertBasis⟩ := minimaProduct_le_of_absolute_basis K
    refine ⟨c ^ r * A ^ finrank ℚ K * √(n.choose r : ℝ) ^ finrank ℚ K,
      mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hc) _) (pow_nonneg hA _))
        (pow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
    intro U dim
    obtain ⟨z, hi, hmem, heights⟩ := basis U dim
    exact (convertBasis n U A hA z hi hmem heights).trans_eq (by rw [dim])
  choose E hE bound using each
  refine ⟨∑ r ∈ Finset.range (n + 1), E r, ?_⟩
  intro U
  have hr : finrank K U ≤ n := (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun K)
  exact (bound (finrank K U) U rfl).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun r _ ↦ hE r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    (Height.mulHeight_pos _).le)

end DimensionGrowth
