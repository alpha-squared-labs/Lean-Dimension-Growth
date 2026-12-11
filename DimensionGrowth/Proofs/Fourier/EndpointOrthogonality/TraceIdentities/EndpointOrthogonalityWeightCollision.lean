/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPowerCollisionObstruction
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalPowerSums

/-! A failure of descent requires a common excessive integral Weil weight
in opposite degrees, with two distinct roots having equal splitting powers. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open Deligne

/-- Two distinct roots of the same weight above the cutoff, in opposite
cohomological parities, in a single fibre of the splitting power map. -/
def splitWeightCollision (n v m : ℕ) (Q : ℝ) (s : ℕ → Multiset ℂ) : Prop :=
  ∃ i ≤ 2*n, ∃ j ≤ 2*n, ∃ w : ℤ, (v:ℤ) < w ∧ w ≤ (i:ℤ) ∧ w ≤ (j:ℤ) ∧ i%2 ≠ j%2 ∧
    ∃ α ∈ s i, ∃ β ∈ s j, ‖α‖ = Q^((w:ℝ)/2) ∧ ‖β‖ = Q^((w:ℝ)/2) ∧ α ≠ β ∧ α^m = β^m

/-- Weight parity agreement in degrees above the target rules out a
collision. For any given excessive weight, equality of the degree
parities suffices regardless of the parities at other weights. -/
theorem noSplitWeightCollision_of_weightParity (n v m : ℕ) (Q : ℝ) (s : ℕ → Multiset ℂ)
    (parity : ∀ i ≤ 2*n, ∀ j ≤ 2*n, ∀ w : ℤ, (v:ℤ) < w →
      (∃ α ∈ s i, ‖α‖ = Q^((w:ℝ)/2)) → (∃ β ∈ s j, ‖β‖ = Q^((w:ℝ)/2)) → i%2 = j%2) :
    ¬splitWeightCollision n v m Q s := by
  rintro ⟨i,hi,j,hj,w,large,_,_,opp,α,ha,β,hb,wa,wb,_,_⟩
  exact opp (parity i hi j hj w large ⟨α,ha,wa⟩ ⟨β,hb,wb⟩)

/-- Growth on the multiples plus absence of a weight collision gives
the desired rate at every power, including nonsplitting powers. -/
theorem allRootTraces_of_noSplitWeightCollision (n v m : ℕ) (Q : ℝ) (s : ℕ → Multiset ℂ)
    (one : 1 < Q) (hm : 0 < m) (N : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (weight : ∀ i, ∀ α ∈ s i, ∃ w : ℤ, w ≤ (i:ℤ) ∧ ‖α‖ = Q^((w:ℝ)/2))
    (growth : ∀ r ≥ N, ‖alternatingRootPowers n (m*r) s‖ ≤ C*(Q^((v:ℝ)/2))^(m*r))
    (none : ¬splitWeightCollision n v m Q s) (d : ℕ) :
    ‖alternatingRootPowers n d s‖ ≤ (∑ i ∈ Finset.range (2*n+1), (s i).card : ℕ)*(Q^((v:ℝ)/2))^d := by
  classical
  let J := (i : Fin (2*n+1)) × (s i : Type)
  let a (u : J) : ℂ := u.2
  let c (u : J) : ℂ := (-1:ℂ)^u.1.val
  have sum (b : ℕ) : (∑ u : J, c u * a u^b) = alternatingRootPowers n b s := by
    change (∑ u : (i : Fin (2*n+1)) × (s i : Type), _) = _
    rw [Fintype.sum_sigma,alternatingRootPowers,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ x : s i.val, (-1:ℂ)^i.val * (x:ℂ)^b) = _
    rw [← Finset.mul_sum,Finset.sum_eq_multiset_sum]
    exact congrArg ((-1:ℂ)^i.val*·) (congrArg Multiset.sum (Multiset.map_univ (s i) (·^b)))
  have mem (u : J) : a u ∈ s u.1.val := Multiset.count_pos.mp (Nat.zero_lt_of_lt u.2.2.isLt)
  have agree (x y : J) (lar : Q^((v:ℝ)/2) < ‖a x‖) (same : a x^m = a y^m) (diff : a x ≠ a y) :
      c x = c y := by
    obtain ⟨w,xi,ex⟩ := weight _ _ (mem x)
    obtain ⟨w',yi,ey⟩ := weight _ _ (mem y)
    have eqnorm : ‖a x‖ = ‖a y‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne').mp
      (by simpa only [←norm_pow] using congrArg norm same)
    have exps := (Real.strictMono_rpow_of_base_gt_one one).injective (ex.symm.trans (eqnorm.trans ey))
    have eqw : w=w' := by exact_mod_cast (by linarith : (w:ℝ) = w')
    subst w'
    have large := (Real.rpow_lt_rpow_left_iff one).mp (lar.trans_eq ex)
    have vw : (v:ℤ) < w := by exact_mod_cast (by linarith : (v:ℝ) < w)
    have par : x.1.val%2 = y.1.val%2 := by
      by_contra opp
      exact none ⟨_,Nat.le_of_lt_succ x.1.isLt,_,Nat.le_of_lt_succ y.1.isLt,w,vw,xi,yi,opp,
        _,mem x,_,mem y,ex,ey,diff,same⟩
    exact (neg_one_pow_eq_pow_mod_two x.1.val).trans
      ((congrArg ((-1:ℂ)^·) par).trans (neg_one_pow_eq_pow_mod_two y.1.val).symm)
  have card : Fintype.card J = ∑ i ∈ Finset.range (2*n+1), (s i).card := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp [J,Fintype.card_sigma,Multiset.card_coe]
  rw [←sum,←card]
  exact allTraces_of_noOppositeSplitCollision a c (fun u ↦ by simp [c,norm_pow]) (fun u ↦ by simp [c])
    (Real.rpow_pos_of_pos (zero_lt_one.trans one) _) hc m hm N agree (fun r hr ↦ (sum _).symm ▸ growth r hr) d

end DimensionGrowth.EndpointOrthogonality
