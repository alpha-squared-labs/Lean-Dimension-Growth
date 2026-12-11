/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The unnormalized fourth Fourier moment on the actual normal frequencies.
After orthogonality the fourth argument is a+b-c. The remaining frequency
sum stays inside the norm, including its quadratic cancellation. -/

public noncomputable section
open scoped BigOperators ComplexConjugate
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n : ℕ}

private theorem fourierConvolutionSquare (ψ : AddChar k ℂ) (g : Vec k n → ℂ) (l : Vec k n) :
    singleFT ψ g l ^ 2 = singleFT ψ (fun s ↦ ∑ a, g a * g (s-a)) l := by
  classical
  simp only [singleFT,pow_two,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight a) (fun y ↦ g a * g (y-a) * ψ (dot l y))]
  apply Finset.sum_congr rfl
  intro b _
  change _ = g a * g (b+a-a) * ψ (dot l (b+a))
  rw [add_sub_cancel_right,show dot l (b+a) = dot l b + dot l a from dotProduct_add ..,AddChar.map_add_eq_mul]
  ring

private theorem fourierParseval (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (g : Vec k n → ℂ) :
    (↑(∑ l : Vec k n, ‖singleFT ψ g l‖^2) : ℂ) =
      (Fintype.card k : ℂ)^n * ∑ x, g x * conj (g x) := by
  classical
  let P := Vec k n × Vec k n
  have expand (l : Vec k n) : (↑(‖singleFT ψ g l‖^2) : ℂ) =
      ∑ p : P, (g p.1 * conj (g p.2)) * ψ (dot (p.1-p.2) l) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,Fintype.sum_prod_type]
    simp only [singleFT,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul,
      AddChar.starComp_apply (CharP.char_is_prime k (ringChar k)).pos,AddChar.inv_apply]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show dot (a-b) l = dot l a + -(dot l b) by
      change (a-b) ⬝ᵥ l = l ⬝ᵥ a + -(l ⬝ᵥ b)
      rw [sub_dotProduct,dotProduct_comm a l,dotProduct_comm b l,sub_eq_add_neg],AddChar.map_add_eq_mul]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,sum_char_dot ψ hψ]
  rw [Fintype.sum_prod_type]
  simp [sub_eq_zero,Finset.mul_sum,mul_comm]

/-- Exact signed identity in all normal frequencies. The conjugate on
the second pair is retained when summing further coordinates. -/
theorem fourthMoment_signedIdentity {ι : Type*} [Fintype ι] (ψ : AddChar k ℂ)
    (hψ : ψ ≠ 1) (g : ι → Vec k n → ℂ) :
    (↑(∑ v, ∑ l, ‖singleFT ψ (g v) l‖^4) : ℂ) = (Fintype.card k : ℂ)^n *
      ∑ t : Vec k n × Vec k n × Vec k n,
        ∑ v, (g v t.1 * g v t.2.1) * conj (g v t.2.2 * g v (t.1+t.2.1-t.2.2)) := by
  classical
  let P := Vec k n × Vec k n × Vec k n
  let term (v : ι) (t : P) := (g v t.1 * g v t.2.1) * conj (g v t.2.2 * g v (t.1+t.2.1-t.2.2))
  have expand (v : ι) : (↑(∑ l, ‖singleFT ψ (g v) l‖^4) : ℂ) =
      (Fintype.card k : ℂ)^n * ∑ t : P, term v t := by
    let G := fun s ↦ ∑ a, g v a * g v (s-a)
    have square (l : Vec k n) : ‖singleFT ψ (g v) l‖^4 = ‖singleFT ψ G l‖^2 := by
      rw [← fourierConvolutionSquare, norm_pow]; ring
    simp_rw [square]
    rw [fourierParseval ψ hψ]
    congr 1
    rw [Fintype.sum_prod_type]
    simp only [G,map_sum,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
    conv_lhs => enter [2,s]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft a)
      (fun s ↦ ∑ c, g v a * g v (s-a) * conj (g v c * g v (s-c)))]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ c, (g v a * g v (a+b-a)) * conj (g v c * g v (a+b-c))) = _
    simp [term]
  rw [Complex.ofReal_sum]
  simp_rw [expand]
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- A common outer parameter can be summed before taking the absolute
value of each additive quadruple. Both frequency sums are unnormalized. -/
theorem fourthMoment_normalOrthogonality {ι : Type*} [Fintype ι] (ψ : AddChar k ℂ)
    (hψ : ψ ≠ 1) (g : ι → Vec k n → ℂ) :
    ∑ v, ∑ l, ‖singleFT ψ (g v) l‖^4 ≤ residueSize k^n *
      ∑ t : Vec k n × Vec k n × Vec k n,
        ‖∑ v, (g v t.1 * g v t.2.1) * conj (g v t.2.2 * g v (t.1+t.2.1-t.2.2))‖ := by
  have h := congrArg norm (fourthMoment_signedIdentity ψ hψ g)
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_mul,norm_pow,Complex.norm_natCast] at h
  exact h.le.trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))

end DimensionGrowth
