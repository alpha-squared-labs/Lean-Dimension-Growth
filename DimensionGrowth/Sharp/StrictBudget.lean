/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AffineCurveBudget
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-! Use the spare power in the total degree exactly once. In contrast to using the
square of a subcritical budget, the mixed term for conics retains its square root of B. -/
@[expose] public noncomputable section
namespace DimensionGrowth
open MvPolynomial

def Claim.sharpStrictCurveBudget : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A ρ : ℝ), 0 < A → 0 < ρ →
    ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ), ∀ (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ),
      (∀ i, IsProjectiveIdeal (I i)) → (∀ i, DimDegree (I i) 1 (δ i)) →
      (∑ i, (δ i:ℝ)) ≤ A * B ^ (1/2 - ρ) →
      CardBound {x ∈ integralBox K 3 B | ∃ i, 2 ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
        (C * B)

theorem Result.sharpStrictCurveBudget : Claim.sharpStrictCurveBudget := by
  classical
  intro K _ _ A ρ hA pos
  obtain ⟨a, κ, ha, curves⟩ := curveCountingInput_proved.affine K 3 (by decide)
  obtain ⟨L, hL, logs⟩ := logPower_height_bound κ pos
  let D := a * L * (A + 2)
  have hd : 0 < D := by dsimp [D]; positivity
  refine ⟨D * A, mul_pos hd hA, ?_⟩
  intro B hB r I δ prime deg budget
  have u : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le u
  let U := B ^ (1/2:ℝ)
  have pu : 0 < U := Real.rpow_pos_of_pos bp _
  have total : (∑ i, (δ i:ℝ)) ≤ A * U := budget.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le u (sub_le_self _ pos.le)) hA.le)
  let S (i : Fin r) := {x ∈ integralBox K 3 B | 2 ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
  have each (i) : CardBound (S i) ((D*U*B^ρ)*(δ i)) := by
    let d : ℝ := δ i
    have nn : 0 ≤ d := Nat.cast_nonneg _
    by_cases hd : 2 ≤ δ i
    · have hd' : (2:ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd
      have term := affineCurve_degreeFactor bp hd'
      have eachDeg : d ≤ A*U := (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (δ j)) (Finset.mem_univ i)).trans total
      have factor : d*B^(1/d) ≤ (A+2)*U := by linarith
      let base := {x : Vec K 3 | x ∈ integralBox K 3 B ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
      have perCurve : CardBound base (a*d^2*B^(1/d)*(Real.log (3*B))^κ) :=
        curves (I i) (δ i) B (prime i) (deg i) hB hd
      have inside : S i ⊆ base := fun x hx ↦ ⟨hx.1,hx.2.2⟩
      have estimate := CardBound.subset perCurve inside
      refine estimate.weaken (calc
        _ = (a*d)*(d*B^(1/d))*(Real.log (3*B))^κ := by ring
        _ ≤ (a*d)*((A+2)*U)*(L*B^ρ) := mul_le_mul (mul_le_mul_of_nonneg_left factor (mul_nonneg ha.le nn))
          (logs B hB) (pow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
        _ = _ := by dsimp [D,d]; ring)
    · have empty : S i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hx ↦ hd hx.2.1)
      rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩
  let Z := {x ∈ integralBox K 3 B | ∃ i, 2 ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
  have sub : Z ⊆ ⋃ i, S i := by rintro x ⟨hx,i,hd,mem⟩; exact Set.mem_iUnion.mpr ⟨i,hx,hd,mem⟩
  have finite := Set.finite_iUnion fun i ↦ (each i).1
  refine ⟨finite.subset sub,?_⟩
  calc
    (Z.ncard:ℝ) ≤ ∑ i, ((S i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype S)
    _ ≤ ∑ i, (D*U*B^ρ)*(δ i) := Finset.sum_le_sum fun i _ ↦ (each i).2

    _ ≤ (D*U*B^ρ)*(A*B^(1/2-ρ)) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by
      calc
        _ = D*A*((B^(1/2:ℝ)*B^ρ)*B^(1/2-ρ)) := by dsimp only [U]; ring
        _ = D*A*B := by rw [← Real.rpow_add bp, ← Real.rpow_add bp,
          show (1/2:ℝ)+ρ+(1/2-ρ)=1 by ring, Real.rpow_one]

end DimensionGrowth
