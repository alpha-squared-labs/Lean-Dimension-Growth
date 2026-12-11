/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AffineCurveBudget
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-! With a total degree budget of order Bᵗlog B, the remaining curves
cost B²ᵗ times a fixed power of the logarithm for t ≥ 1/2. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem affineNonlinearCurveLogBudget (K : Type) [Field K] [NumberField K] :
    ∃ κ : ℕ, ∀ (t A : ℝ), 1/2≤t → 0<A → ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ),
      ∀ (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (d : Fin r → ℕ),
        (∀ i, IsProjectiveIdeal (I i)) → (∀ i, DimDegree (I i) 1 (d i)) →
        (∑ i, (d i:ℝ)) ≤ A*B^t*Real.log (3*B) →
        CardBound {x ∈ integralBox K 3 B | ∃ i, 2≤d i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
          (C*B^(2*t)*(Real.log (3*B))^κ) := by
  obtain ⟨a,κ,ap,curves⟩ := curveCountingInput_proved.affine K 3 (by decide)
  refine ⟨κ+2,?_⟩
  intro t A half hA
  let C := a*(A+2)
  have cp : 0<C := by dsimp only [C]; positivity
  refine ⟨C*A,mul_pos cp hA,?_⟩
  intro B big r I d prime degree budget
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  let L := Real.log (3*B)
  let U := B^t*L
  have lo : 1≤L := (by linarith [Real.log_three_gt_d9] : (1:ℝ)≤Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have pu : 0<U := mul_pos (Real.rpow_pos_of_pos bp _) (zero_lt_one.trans_le lo)
  have sqrtBound : B^(1/2:ℝ)≤U := (Real.rpow_le_rpow_of_exponent_le bo half).trans
    (le_mul_of_one_le_right (Real.rpow_nonneg bp.le _) lo)
  have sum : (∑ i, (d i:ℝ))≤A*U := budget.trans_eq (mul_assoc ..)
  let S (i : Fin r) := {x ∈ integralBox K 3 B | 2≤d i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
  have each (i : Fin r) : CardBound (S i) ((C*U*L^κ)*(d i)) := by
    let δ : ℝ := d i
    have dn : 0≤δ := Nat.cast_nonneg _
    by_cases high : 2≤d i
    · have dh : (2:ℝ)≤δ := by dsimp only [δ]; exact_mod_cast high
      have di : δ≤A*U := (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (d j)) (Finset.mem_univ i)).trans sum
      have cost : δ*B^(1/δ)≤(A+2)*U := by linarith only [affineCurve_degreeFactor bp dh,di,sqrtBound]
      have count := (curves (I i) (d i) B (prime i) (degree i) big high).subset
        (show S i⊆_ from fun _ hx ↦ ⟨hx.1,hx.2.2⟩)
      apply count.weaken
      calc
        _ = (a*δ)*(δ*B^(1/δ))*L^κ := by dsimp only [δ,L]; ring
        _ ≤ (a*δ)*((A+2)*U)*L^κ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left cost (mul_nonneg ap.le dn)) (pow_nonneg (zero_le_one.trans lo) _)
        _ = _ := by dsimp only [C,δ]; ring
    · have empty : S i=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hx ↦ high hx.2.1)
      rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩
  let Z := {x ∈ integralBox K 3 B | ∃ i, 2≤d i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
  have incl : Z⊆⋃ i, S i := by rintro x ⟨hx,i,hi,on⟩; exact Set.mem_iUnion.mpr ⟨i,hx,hi,on⟩
  have finite := Set.finite_iUnion fun i ↦ (each i).1
  refine ⟨finite.subset incl,?_⟩
  calc (Z.ncard:ℝ) ≤ ∑ i, ((S i).ncard:ℝ) := by
        exact_mod_cast (Set.ncard_le_ncard incl finite).trans (Set.ncard_iUnion_le_of_fintype S)
       _ ≤ ∑ i, (C*U*L^κ)*(d i) := Finset.sum_le_sum fun i _ ↦ (each i).2
       _ ≤ (C*U*L^κ)*(A*U) := by
         rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left sum (by positivity)
       _ = _ := by
         dsimp only [U]
         rw [show 2*t=t+t by ring,Real.rpow_add bp,pow_add]
         change _=C*A*(B^t*B^t)*(L^κ*L^2)
         ring

end DimensionGrowth
