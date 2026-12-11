/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The absolute value of a quadratic Gauss sum, including its radical, and the
nonzero inverse-difference contribution to the fourth moment. -/

public noncomputable section
open scoped BigOperators Matrix Classical

namespace DimensionGrowth

variable {k : Type*} [Field k] [Fintype k] {n : ℕ}

private theorem phase_norm_sq (ψ : AddChar k ℂ) (f : Vec k n → k) :
    (↑(‖phaseSum ψ Set.univ f‖ ^ 2) : ℂ) =
      ∑ h : Vec k n, ∑ y : Vec k n, ψ (f (h+y) - f y) := by
  classical
  simp only [phaseSum, Set.mem_univ, ite_true, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, Finset.sum_mul, Finset.mul_sum,
    AddChar.starComp_apply (CharP.char_is_prime k (ringChar k)).pos, AddChar.inv_apply,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  calc
    ∑ y, ∑ x, ψ (f x - f y) = ∑ y, ∑ h, ψ (f (h+y) - f y) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.addRight y) (fun x ↦ ψ (f x - f y))).symm
    _ = _ := Finset.sum_comm

omit [Fintype k] in
private theorem quadratic_difference (A : Mat k n) (hA : A.IsSymm) (v h y : Vec k n) :
    quad A (h+y) + dot v (h+y) - (quad A y + dot v y) =
      (quad A h + dot v h) + dot ((2:k) • A.mulVec h) y := by
  change (h+y) ⬝ᵥ A.mulVec (h+y) + v ⬝ᵥ (h+y) - (y ⬝ᵥ A.mulVec y + v ⬝ᵥ y) =
    (h ⬝ᵥ A.mulVec h + v ⬝ᵥ h) + ((2:k) • A.mulVec h) ⬝ᵥ y
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    hA.dotProduct_mulVec_comm (x := h) (y := y), smul_dotProduct, smul_eq_mul,
    dotProduct_comm (A.mulVec h) y]
  ring

/-- Squaring and translating kills every difference outside the kernel.
The surviving linear twist is summed over the kernel as a vector space. -/
private theorem quadratic_norm_sq (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    (A : Mat k n) (hA : A.IsSymm) (v : Vec k n) :
    (↑(‖phaseSum ψ Set.univ (fun x ↦ quad A x + dot v x)‖ ^ 2) : ℂ) =
      (Fintype.card k : ℂ)^n * ∑ w : LinearMap.ker A.mulVecLin, ψ (dot v w.val) := by
  classical
  rw [phase_norm_sq]
  simp_rw [quadratic_difference A hA, ψ.map_add_eq_mul (quad A _ + dot v _) _,
    ← Finset.mul_sum, sum_char_dot ψ hψ]
  have term (h : Vec k n) :
      ψ (quad A h + dot v h) *
          (if (2:k) • A.mulVec h = 0 then (Fintype.card k : ℂ)^n else 0) =
        (Fintype.card k : ℂ)^n * (if A.mulVec h = 0 then ψ (dot v h) else 0) := by
    by_cases hh : A.mulVec h = 0
    · simp [hh, quad, dot, mul_comm]
    · simp [hh, Ring.two_ne_zero hchar]
  simp_rw [term]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (p := fun w ↦ w ∈ LinearMap.ker A.mulVecLin)
    (fun _ ↦ by simp [LinearMap.mem_ker]) _

/-- For a compatible twist the norm is q^(n-r/2); a nontrivial restriction of
the linear functional to the radical forces exact cancellation. -/
theorem quadratic_rank_radical (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    (A : Mat k n) (hA : A.IsSymm) (v : Vec k n) :
    let S := phaseSum ψ Set.univ (fun x ↦ quad A x + dot v x)
    ((∀ w, A.mulVec w = 0 → dot v w = 0) → ‖S‖ = residueSize k ^ ((n:ℝ)-A.rank/2)) ∧
    ((∃ w, A.mulVec w = 0 ∧ dot v w ≠ 0) → S = 0) := by
  classical
  let W := LinearMap.ker A.mulVecLin
  let L := (dotProductEquiv k (Fin n) v).domRestrict W
  let S := phaseSum ψ Set.univ (fun x ↦ quad A x + dot v x)
  have hs := quadratic_norm_sq ψ hψ hchar A hA v
  change (↑(‖S‖ ^ 2) : ℂ) = (Fintype.card k : ℂ)^n * ∑ w : W, ψ (L w) at hs
  rw [sum_char_linear ψ hψ] at hs
  constructor
  · intro hv
    have hL : L = 0 := LinearMap.ext (fun w ↦ hv w.val w.property)
    rw [ite_eq_left hL, Module.card_eq_pow_finrank (K := k) (V := W), Nat.cast_pow] at hs
    have hs' : ‖S‖^2 = (residueSize k)^n * (residueSize k)^(Module.finrank k W) := by
      unfold residueSize
      exact_mod_cast hs
    have hr : A.rank + Module.finrank k W = n := by
      simpa [W, Matrix.finrank_range_mulVecLin] using A.mulVecLin.finrank_range_add_finrank_ker
    have hq : 0 < residueSize k := by unfold residueSize; positivity
    change ‖S‖ = _
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hq.le _)).mp
    rw [hs', ← Real.rpow_natCast, ← Real.rpow_natCast (residueSize k) (Module.finrank k W),
      ← Real.rpow_add hq, ← Real.rpow_natCast (residueSize k ^ _) 2, ← Real.rpow_mul hq.le]
    congr 1
    have hr' : (A.rank:ℝ) + Module.finrank k W = n := by exact_mod_cast hr
    push_cast
    linarith
  · rintro ⟨w, hw, hv⟩
    have hL : L ≠ 0 := fun h ↦ hv (DFunLike.congr_fun h (⟨w, hw⟩ : W))
    simp only [hL, ite_false, mul_zero] at hs
    have hz : ‖S‖^2 = 0 := by exact_mod_cast hs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Each nonzero inverse difference leaves a nonsingular six-variable
quadratic form. The three three-dimensional sums and their prefactor give q^15. -/
theorem inverseDifference : Claim.inverseDifference := by
  intro k _ _ _ ψ A hψ hchar hA hdet u σ hσ
  let q := residueSize k
  have hq : 0 ≤ q := by dsimp [q, residueSize]; positivity
  have hsum (c : k) (hc : c ≠ 0) (v : Vec k 6) :
      ‖phaseSum ψ Set.univ (fun x ↦ c*quad A x + dot v x)‖ = q^3 := by
    let M := c • A
    have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr <| isUnit_iff_ne_zero.mpr <| by
      simp [M, hc, hdet]
    have hr : M.rank = 6 := by simpa using M.rank_of_isUnit hM
    have hf (x : Vec k 6) : quad M x = c*quad A x := by
      change dotProduct x ((c • A).mulVec x) = c * dotProduct x (A.mulVec x)
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h := (quadratic_rank_radical ψ hψ hchar M (hA.smul c) v).1 (fun w hw ↦ by
      have hw0 : w = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hM
        (hw.trans (Matrix.mulVec_zero M).symm)
      simp [hw0, dot])
    simp_rw [hf] at h
    rw [hr] at h
    norm_num [q] at h ⊢
    exact h
  let Δ := signedDifference (fun x : Vec k 3 ↦ (x 0)⁻¹)
  calc
    _ ≤ q^3 * (∑ _a : Vec k 3, ∑ _b : Vec k 3, ∑ _c : Vec k 3, q^3) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
      gcongr with a _ b _ c _
      by_cases h : Δ a b c = 0
      · rw [ite_eq_left h]
        exact pow_nonneg hq _
      · rw [ite_eq_right h, hsum _ (div_ne_zero (neg_ne_zero.mpr h) hσ)]
    _ = q^15 := by simp [q, residueSize]; ring

end DimensionGrowth
