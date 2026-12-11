/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightEigenvalues
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightTrace
import Mathlib.Algebra.Order.Chebyshev

/-! The numerical step in the nine-variable fourth-moment argument on a smooth stratum. A pure top
trace is compared with the original signed trace, with a full weight gap.
The constants may depend on this stratum but not on the extension degree. -/

public noncomputable section
open scoped BigOperators
namespace DimensionGrowth

/-- Transfer a pure second-moment lower bound past a lower-weight error
and apply Cauchy--Schwarz on the actual finite set of rational points. -/
theorem fourthMoment_of_topTrace {α : Type*} (s : Finset α) (top phase : α → ℂ)
    (L : ℝ) (hL : 0 ≤ L) (pureLower : L ≤ ∑ z ∈ s, ‖top z‖^2)
    (error : ∑ z ∈ s, ‖top z-phase z‖^2 ≤ L/4) :
    L^2 ≤ 16*(s.card:ℝ)* ∑ z ∈ s, ‖phase z‖^4 := by
  have split (z : α) : ‖top z‖^2 ≤ 2*‖phase z‖^2+2*‖top z-phase z‖^2 := by
    have tri : ‖top z‖ ≤ ‖phase z‖+‖top z-phase z‖ := by
      simpa [add_sub_cancel] using norm_add_le (phase z) (top z-phase z)
    have sq := pow_le_pow_left₀ (norm_nonneg (top z)) tri 2
    nlinarith only [sq, sq_nonneg (‖phase z‖-‖top z-phase z‖)]
  have total := pureLower.trans (Finset.sum_le_sum fun z _ ↦ split z)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at total
  have traceLower : L ≤ 4* ∑ z ∈ s, ‖phase z‖^2 := by linarith
  have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun z ↦ ‖phase z‖^2)
  simp only [← pow_mul] at cs
  nlinarith only [pow_le_pow_left₀ hL traceLower 2, cs]

/-- At cardinality Q, the squared pointwise error is O(Q^(i-1)).
This includes i=0. A stratum of dimension a then contributes a
fourth moment of order at least Q^(a+2i) once Q is large enough. -/
theorem fourthMoment_stratum_lower {α : Type*} (s : Finset α) (top phase : α → ℂ)
    (Q c P E : ℝ) (a i : ℕ) (hQ : 0 < Q) (hc : 0 < c)
    (large : 4*P*E^2 ≤ c*Q) (points : (s.card:ℝ) ≤ P*Q^a)
    (pureLower : c*Q^(a+i) ≤ ∑ z ∈ s, ‖top z‖^2)
    (pointError : ∀ z ∈ s, ‖top z-phase z‖ ≤ E*Q^(((i:ℝ)-1)/2)) :
    c^2*Q^(a+2*i) ≤ 16*P* ∑ z ∈ s, ‖phase z‖^4 := by
  have errorSq (z) (hz : z ∈ s) : ‖top z-phase z‖^2 ≤ E^2*Q^i/Q := by
    have sq := pow_le_pow_left₀ (norm_nonneg _) (pointError z hz) 2
    rw [mul_pow,← Real.rpow_natCast (Q^(((i:ℝ)-1)/2)) 2,← Real.rpow_mul hQ.le] at sq
    norm_num at sq
    convert sq using 1
    rw [Real.rpow_sub hQ,Real.rpow_natCast,Real.rpow_one]
    ring
  have error : ∑ z ∈ s, ‖top z-phase z‖^2 ≤ c*Q^(a+i)/4 := calc
    _ ≤ ∑ z ∈ s, E^2*Q^i/Q := Finset.sum_le_sum errorSq
    _ = (s.card:ℝ)*(E^2*Q^i/Q) := by simp [nsmul_eq_mul]
    _ ≤ (P*Q^a)*(E^2*Q^i/Q) := mul_le_mul_of_nonneg_right points (by positivity)
    _ ≤ _ := by
      rw [pow_add]
      apply (le_div_iff₀ (by norm_num : 0 < (4:ℝ))).mpr
      field_simp
      nlinarith only [large]
  let F := ∑ z ∈ s, ‖phase z‖^4
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ by positivity
  have main := fourthMoment_of_topTrace s top phase (c*Q^(a+i)) (by positivity) pureLower error
  have upper : 16*(s.card:ℝ)*F ≤ 16*(P*Q^a)*F :=
    mul_le_mul_of_nonneg_right (by linarith) hF
  apply (le_of_mul_le_mul_right ?_ (show 0 < Q^a by positivity) : _)
  calc
    c^2*Q^(a+2*i)*Q^a = (c*Q^(a+i))^2 := by rw [pow_add,pow_add,pow_mul]; ring
    _ ≤ 16*(P*Q^a)*F := main.trans upper
    _ = (16*P*F)*Q^a := by ring

/-- A fourth-moment bound on a sequence of extensions of unbounded
cardinality detects the dimension of a positive-rank pure stratum.
The exponent A may be a negative integer. -/
theorem topWeight_stratum_dimension {α : ℕ → Type*} (s : (j : ℕ) → Finset (α j))
    (top phase : (j : ℕ) → α j → ℂ) (Q : ℕ → ℝ) (a i : ℕ) (A : ℤ)
    (c P E C : ℝ) (hc : 0 < c) (hP : 0 ≤ P)
    (one : ∀ j, 1 ≤ Q j) (unbounded : ∀ R : ℝ, ∃ j, R ≤ Q j)
    (points : ∀ j, ((s j).card:ℝ) ≤ P*(Q j)^a)
    (pureLower : ∀ j, c*(Q j)^(a+i) ≤ ∑ z ∈ s j, ‖top j z‖^2)
    (pointError : ∀ j z, z ∈ s j → ‖top j z-phase j z‖ ≤ E*(Q j)^(((i:ℝ)-1)/2))
    (fourth : ∀ j, ∑ z ∈ s j, ‖phase j z‖^4 ≤ C*(Q j)^A) :
    (a:ℤ) ≤ A-2*i := by
  by_contra fail
  have gap : A+1 ≤ (a+2*i:ℕ) := by push_cast; omega
  obtain ⟨j,hj⟩ := unbounded (max (4*P*E^2/c) (16*P*C/c^2+1))
  let q := Q j
  have hq : 0 < q := zero_lt_one.trans_le (one j)
  have large : 4*P*E^2 ≤ c*q := by
    have := (div_le_iff₀ hc).mp ((le_max_left ..).trans hj)
    linarith
  have strict : 16*P*C < c^2*q := by
    have p := (le_max_right ..).trans hj
    have lt : 16*P*C/c^2 < q := by dsimp [q]; linarith
    simpa [mul_comm] using (div_lt_iff₀ (sq_pos_of_pos hc)).mp lt
  have ex : q^A*q ≤ q^(a+2*i) := by
    rw [← zpow_add_one₀ hq.ne',← zpow_natCast]
    exact zpow_le_zpow_right₀ (one j) gap
  have base := fourthMoment_stratum_lower (s j) (top j) (phase j) q c P E a i hq hc
    large (points j) (pureLower j) (pointError j)
  have upper := base.trans (mul_le_mul_of_nonneg_left (fourth j) (show 0 ≤ 16*P by positivity))
  have le : c^2*(q^A*q) ≤ 16*P*(C*q^A) :=
    (mul_le_mul_of_nonneg_left ex (sq_nonneg c)).trans upper
  have opposite := mul_lt_mul_of_pos_right strict (show 0 < q^A by positivity)
  nlinarith only [le,opposite]

/-- The whole numerical implication in `Claim.detectTopWeight`, starting with the
End(L) trace formula on one stratum. Only positive extension degrees
are required. All constants may depend on the fixed stratum. -/
theorem topWeight_dimension_of_endomorphismTrace {U V : Type*} [Fintype U] [Nonempty U] [Fintype V]
    {α : ℕ → Type*} (s : (j : ℕ) → Finset (α j)) (top phase : (j : ℕ) → α j → ℂ)
    (u : U → Circle) (v coeff : V → ℂ) (small : ∀ y, ‖v y‖ < 1)
    (q : ℝ) (hq : 1 < q) (a i : ℕ) (A : ℤ) (P E C : ℝ) (hP : 0 ≤ P)
    (formula : ∀ j, 0 < j → ∑ z ∈ s j, ‖top j z‖^2 = (q^j)^(a+i)*
      ((∑ x, (u x:ℂ)^j)+∑ y, coeff y*(v y)^j).re)
    (points : ∀ j, 0 < j → ((s j).card:ℝ) ≤ P*(q^j)^a)
    (pointError : ∀ j, 0 < j → ∀ z ∈ s j, ‖top j z-phase j z‖ ≤ E*(q^j)^(((i:ℝ)-1)/2))
    (fourth : ∀ j, 0 < j → ∑ z ∈ s j, ‖phase j z‖^4 ≤ C*(q^j)^A) :
    (a:ℤ) ≤ A-2*i := by
  choose j large lower using fun m : ℕ ↦
    pureTrace_secondMoment_cofinal s top u v coeff small q (zero_lt_one.trans hq) a i formula (m+1)
  have pos (m) : 0 < j m := (Nat.zero_lt_succ m).trans_le (large m)
  apply topWeight_stratum_dimension (fun m ↦ s (j m)) (fun m ↦ top (j m)) (fun m ↦ phase (j m))
    (fun m ↦ q^(j m)) a i A (1/2) P E C (by norm_num) hP (fun _ ↦ one_le_pow₀ hq.le) _ 
    (fun m ↦ points _ (pos m)) lower (fun m ↦ pointError _ (pos m)) (fun m ↦ fourth _ (pos m))
  intro R
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop R).exists
  exact ⟨m,hm.trans (pow_le_pow_right₀ hq.le ((Nat.le_succ m).trans (large m)))⟩

end DimensionGrowth
