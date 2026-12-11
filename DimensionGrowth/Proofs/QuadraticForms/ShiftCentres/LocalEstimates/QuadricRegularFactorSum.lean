/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorCompatibility

/-! Actual two-scalar regular sums in the marked rank-four branch. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor
variable {k : Type} [Field k] [Fintype k]

theorem original_sum (F : Poly k (7+3)) (M : Mat k 7) (sym : M.IsSymm) (rank : M.rank = 4)
    (B : Fin 7 → Poly k 3) (L : Vec k 7 →ₗ[k] Vec k 3) (l : Dual k (Vec k 3)) (nl : l ≠ 0)
    (kill : ∀ x, L (M *ᵥ x) = 0) (output : ∀ t, L (quadricZeroCentreOutputs B t) = l t • t)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F = quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (marked : ∀ t ∈ O, l t ≠ 0) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (d v : Vec k 7) (p η : Vec k 3) :
    let q := residueSize k
    ‖quadricRegularCentreScalarPiece F O ψ d v p η‖ ≤
      2*q^5 + if ∃ μ : k, p = μ • L v then q^6 else 0 := by
  classical
  intro q
  let μ : ℝ := if ∃ c : k, p = c • L v then 1 else 0
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let keep (b r : k) (t : Vec k 3) := t∈O ∧ t+p∈O ∧ b*r*(b+r) ≠ 0 ∧ quadricCentreCoefficient t p b r ≠ 0
  let term (b r : k) (t : Vec k 3) := if keep b r t then
    ∑ x : Vec k 7, ψ (quadricCentrePhase M B C d v t p η b r x) else 0
  let S (b r : k) := Finset.univ.filter (fun t : Vec k 3 ↦ t∈O ∧ t+p∈O ∧ b*r*(b+r) ≠ 0 ∧
    quadricCentreCoefficient t p b r ≠ 0 ∧ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range)
  have counted (b r : k) : ((S b r).card:ℝ) ≤ 2 + if spike L v l p b r then q^2 else 0 := by
    have h := slice_card M B L l nl kill output O marked d v p b r
    change ((S b r).card:ℝ) ≤ 2 + if spike L v l p b r then (Fintype.card k:ℝ)^2 else 0
    by_cases test : spike L v l p b r <;> simp only [test,ite_true,ite_false] at h ⊢ <;> exact_mod_cast h
  have one (b r : k) : ‖∑ t : Vec k 3,term b r t‖ ≤
      (2 + if spike L v l p b r then q^2 else 0)*q^5 := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ t : Vec k 3, if t ∈ S b r then q^5 else 0 := by
        apply Finset.sum_le_sum
        intro t _
        by_cases on : keep b r t
        · have ⟨away,hit⟩ := quadricRegularCentre_tangentSum ψ nt odd M sym B C d v t p η b r on.2.2.2
          by_cases yes : quadricCentreFrequency M B d v t p b r ∈ M.mulVecLin.range
          · have mem : t ∈ S b r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,on.1,on.2.1,on.2.2.1,on.2.2.2,yes⟩
            simp only [term,on,ite_true,mem]
            rw [hit yes,rank]
            change q^((7:ℝ)-4/2) ≤ q^5
            norm_num
          · have no : t ∉ S b r := fun h ↦ yes (Finset.mem_filter.mp h).2.2.2.2.2
            simp [term,on,no,away yes]
        · simp only [term,ite_eq_right on,norm_zero]
          split_ifs <;> positivity
      _ = ((S b r).card:ℝ)*q^5 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (counted b r) (pow_nonneg qp.le _)
  have scalars (b : k) : ((Finset.univ.filter (spike L v l p b)).card:ℝ) ≤ μ := by
    by_cases hit : ∃ c : k, p=c • L v
    · rw [show μ=1 from ite_eq_left hit]
      exact_mod_cast spike_unique L l v p b
    · have empty : Finset.univ.filter (spike L v l p b) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun r mem ↦ hit (spike_support L l v p (Finset.mem_filter.mp mem).2)
      simp [empty,μ,hit]
  have fixed (b : k) : ‖∑ r : k,∑ t : Vec k 3,term b r t‖ ≤ (2*q+μ*q^2)*q^5 := by
    apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun r _ ↦ one b r)).trans ?_)
    rw [←Finset.sum_mul,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have sum : (∑ r : k,if spike L v l p b r then q^2 else 0) =
        ((Finset.univ.filter (spike L v l p b)).card:ℝ)*q^2 := by rw [←Finset.sum_filter];simp
    rw [sum]
    change (q*2+_)*q^5 ≤ _
    rw [mul_comm q 2]
    gcongr
    exact scalars b
  rw [quadricRegularCentreScalarPiece,quadricCentre_scalarPiece_fibres F M B C model O
    (fun t b r ↦ b*r*(b+r)≠0 ∧ quadricCentreCoefficient t p b r≠0) ψ d v p η,
    norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  convert_to q⁻¹^2*‖∑ b : k,∑ r : k,∑ t : Vec k 3,term b r t‖ ≤ _ using 1
  · dsimp only [term,keep];congr! 7
  calc
    _ ≤ q⁻¹^2*(∑ _b : k, (2*q+μ*q^2)*q^5) := mul_le_mul_of_nonneg_left
      ((norm_sum_le ..).trans (Finset.sum_le_sum (fun b _ ↦ fixed b))) (sq_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change q⁻¹^2 * (q * ((2*q+μ*q^2)*q^5)) = _
      by_cases h : ∃ c : k, p=c • L v <;> simp [μ,h] <;> field_simp

end DimensionGrowth.QuadricRegularFactor
