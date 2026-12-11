/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeWindow
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeOrders
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Sum the lower orders of the same original minor ideal, retaining both
the coefficient of log t and the deletion of a prescribed prime ideal. -/

public noncomputable section
open scoped BigOperators Classical
namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

/-- With one polynomially bounded good-reduction certificate and one per
row, the window estimates sum the local bounds. The finite sum at the
right is exactly the prime-to-P sum used by `Claim.otherPrimesGain`. -/
theorem sum_otherPrime_orders (pr : Claim.primeIdealEstimates) (A D E : ℝ)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hE : 0 ≤ E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : ℝ) (t r m : ℕ) (c : ℝ), 2 ≤ B → 1 ≤ t → 1 ≤ r →
    (t:ℝ) ≤ B^A → 0 ≤ c → c ≤ 8 → (m:ℝ) ≤ 5*(t:ℝ)^(r-1) →
    ∀ (P I : Ideal (Integers K)) (a : Integers K) (b : Fin m → Integers K),
    a ≠ 0 → ((Ideal.span {a}).absNorm:ℝ) ≤ B^A →
    (∀ i, b i ≠ 0) → (∀ i, ((Ideal.span {b i}).absNorm:ℝ) ≤ B^A) →
    let l := Real.log (3*B)
    let M := c*t^r
    let v := fun J ↦ ((sSup {i : ℕ | I ≤ J^i} : ℕ):ℝ)
    (∀ J : Ideal (Integers K), J ≠ ⊥ → J.IsMaximal → J ≠ P → a ∉ J →
      D*l^2 < J.absNorm → (J.absNorm:ℝ) ≤ t/l →
      let q : ℝ := J.absNorm
      let u : ℝ := (Finset.univ.filter (fun i ↦ b i ∈ J)).card
      M/q - (E/l)*(M/q) - (5*t:ℝ)*(u/q) - 19*(t:ℝ)^(r-1) ≤ v J) →
    let S := {J : Ideal (Integers K) | J ≠ ⊥ ∧ J.IsPrime ∧ J ≠ P ∧ (J.absNorm:ℝ) ≤ t}
    M*Real.log t - C*(t:ℝ)^r*Real.log l ≤ ∑ᶠ J ∈ S, v J * Real.log J.absNorm := by
  obtain ⟨w,hw,window⟩ := otherPrime_window K pr A D hA hD
  let c₀ := 8*w + 8*E*w + 25*A + 19*w
  let l₀ := Real.log (Real.log 6)
  have six : (1:ℝ) < Real.log 6 := (by linarith [Real.log_three_gt_d9] : (1:ℝ) < Real.log 3).trans
    (Real.log_lt_log (by norm_num) (by norm_num))
  have pos₀ : 0 < l₀ := Real.log_pos six
  have cpos : 1 ≤ c₀ := by dsimp [c₀]; nlinarith [mul_nonneg hE (show 0 ≤ w by linarith)]
  refine ⟨c₀*(1+1/l₀),le_mul_of_one_le_right (by linarith : (0:ℝ) ≤ c₀)
    (by linarith [one_div_pos.mpr pos₀]) |>.trans' cpos,?_⟩
  intro B t r m c hB ht hr sz hc cmax hm P I a b na sa nb sb l M v localBound S
  obtain ⟨T,props,lo,hi,logs⟩ := window B t hB (by exact_mod_cast ht) sz P a na sa
  let W := ∑ J ∈ T, Real.log J.absNorm / J.absNorm
  let u (J : Ideal (Integers K)) : ℝ := (Finset.univ.filter (fun i ↦ b i ∈ J)).card
  let U := ∑ J ∈ T, u J*(Real.log J.absNorm/J.absNorm)
  let H := (t:ℝ)^(r-1)
  let V := (t:ℝ)^r
  have HV : H*t = V := by dsimp [H,V]; rw [← pow_succ,Nat.sub_add_cancel hr]
  have vp : 0 ≤ V := pow_nonneg (Nat.cast_nonneg _) _
  have hp : 0 ≤ H := pow_nonneg (Nat.cast_nonneg _) _
  have mp : 0 ≤ M := mul_nonneg hc vp
  have mmax : M ≤ 8*V := mul_le_mul_of_nonneg_right cmax vp
  have hll : Real.log 6 ≤ l := Real.log_le_log (by norm_num) (by linarith)
  have lp : 0 < l := by linarith
  have hl : 1 ≤ l := by linarith
  have hlog := Real.log_nonneg hl
  have lmin : l₀ ≤ Real.log l := Real.log_le_log (by linarith) hll
  have rowLoss : U ≤ m*A/l := discardedRows_primeLogLoss T b hB (by linarith) nb sb (fun J j ↦
    ⟨(props J j).2.1, (le_mul_of_one_le_left (sq_nonneg l) hD).trans (props J j).2.2.2.2.1.le⟩)
  have lpos (J : Ideal (Integers K)) (nJ : J ≠ ⊥) : 0 ≤ Real.log J.absNorm :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp nJ))
  have term (J) (j : J ∈ T) :=
    mul_le_mul_of_nonneg_right (localBound J (props J j).1 (props J j).2.1 (props J j).2.2.1
      (props J j).2.2.2.1 (props J j).2.2.2.2.1 (props J j).2.2.2.2.2) (lpos J (props J j).1)
  have sum : M*W - (E/l)*M*W - (5*t:ℝ)*U - 19*H*(∑ J ∈ T, Real.log J.absNorm) ≤
      ∑ J ∈ T, v J*Real.log J.absNorm := by
    dsimp only [W,U]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro J j
    convert term J j using 1
    ring
  have sub : (T : Set _) ⊆ S := by
    intro J h
    obtain ⟨nz,mx,ne,_,_,up⟩ := props J h
    exact ⟨nz,mx.isPrime,ne,up.trans (div_le_self (Nat.cast_nonneg _) hl)⟩
  have fin : S.Finite := (primesUpTo_finite K t).subset (fun J h ↦ ⟨h.1,h.2.1,h.2.2.2⟩)
  have ext := Finset.sum_le_sum_of_subset_of_nonneg (show T ⊆ fin.toFinset from fun _ h ↦ fin.mem_toFinset.mpr (sub h))
    (fun J h _ ↦ mul_nonneg (Nat.cast_nonneg (sSup {i : ℕ | I ≤ J^i})) (lpos J (fin.mem_toFinset.mp h).1))
  rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  apply le_trans _ (sum.trans ext)
  have main := mul_le_mul_of_nonneg_left lo mp
  have miss := mul_le_mul_of_nonneg_right mmax (mul_nonneg (show 0 ≤ w by linarith) (by linarith : 0 ≤ 1+Real.log l))
  have fieldLoss : (E/l)*M*W ≤ 8*E*w*V := calc
    _ ≤ E/l*M*(w*l) := mul_le_mul_of_nonneg_left hi (mul_nonneg (div_nonneg hE lp.le) mp)
    _ = E*w*M := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left mmax (mul_nonneg hE (by linarith))).trans_eq (by ring)
  have rows : (5*t:ℝ)*U ≤ 25*A*V := calc
    _ ≤ (5*t:ℝ)*(m*A) := mul_le_mul_of_nonneg_left
      (rowLoss.trans (div_le_self (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hl)) (by positivity)
    _ ≤ (5*t:ℝ)*(5*H*A) := by gcongr
    _ = _ := by rw [← HV]; ring
  have rounding : 19*H*(∑ J ∈ T, Real.log J.absNorm) ≤ 19*w*V :=
    (mul_le_mul_of_nonneg_left logs (by positivity)).trans_eq (by rw [← HV]; ring)
  change Real.log t-w*(1+Real.log l) ≤ W at lo
  change M*(Real.log t-w*(1+Real.log l)) ≤ M*W at main
  have extra : 8*E*w+25*A+19*w ≥ 0 := by positivity
  have safe := mul_nonneg (mul_nonneg extra vp) hlog
  have loss : 1+Real.log l ≤ (1+1/l₀)*Real.log l := by
    have := (le_div_iff₀ pos₀).mpr (by simpa using lmin : 1*l₀ ≤ Real.log l)
    linarith only [this,show Real.log l/l₀ = (1/l₀)*Real.log l by ring]
  have pad := mul_le_mul_of_nonneg_left loss (mul_nonneg (show 0 ≤ c₀ by linarith) vp)
  change M*Real.log t-c₀*(1+1/l₀)*V*Real.log l ≤ _
  dsimp only [c₀] at pad
  dsimp only [c₀]
  linarith only [main,miss,fieldLoss,rows,rounding,safe,pad]

end DimensionGrowth
